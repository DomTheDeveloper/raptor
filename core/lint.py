"""Preview exact, checked source edits. Building never writes a .rap input."""

import ast
import difflib
import os
from pathlib import Path
import re
import stat
import tempfile

from . import polynomial, scalar, search
from .build import locked, request
from .cache import Cache
from .plan import digest, need, node


# Match only the value span on a direct return from an explicit integer function.
# Keep original line endings, spacing, comments, signature and all surrounding code.
RETURN = re.compile(
    r"^(?P<header>(?:(?:halt|mayhalt|finite|open) +)?def +(?P<name>[A-Za-z_]\w*)"
    r"\((?P<args>[^()\r\n]*)\) *-> *int:)[ \t]*(?:#[^\r\n]*)?\r?\n"
    r"    return +(?P<value>[A-Za-z0-9_()+*/% -]+?)(?=[ \t]*(?:#[^\r\n]*)?\r?$)",
    re.ASCII | re.MULTILINE,
)
PARAM = re.compile(r" *([A-Za-z_]\w*) *: *(nonzero +)?int *", re.ASCII)


def admit(src):
    result = node(src, "scalar")["g"]
    need(result.get("ok"), result.get("code", "invalid program") + " " + result.get("message", ""))


def tree(expr, names):
    if len(expr) > 2048 or any(not re.fullmatch("0|[1-9][0-9]*", n)
                               for n in re.findall(r"\b[0-9]\w*", expr)):
        raise ValueError("unsupported spelling")
    raw = ast.parse(expr, mode="eval").body
    nodes = list(ast.walk(raw))
    if len(nodes) > 256 or any(isinstance(n, ast.Name) and n.id not in names for n in nodes):
        raise ValueError("unsupported expression")
    return scalar.parse(raw)


def readable(expr):
    """Flatten associative chains of exact operands for humans, never for code generation."""
    if not isinstance(expr, tuple):
        return str(expr)
    op, left, right = expr
    if op not in ("+", "*"):
        return scalar.text(expr)

    def parts(value):
        if isinstance(value, tuple) and value[0] == op:
            return parts(value[1]) + parts(value[2])
        return [value]

    values = parts(expr)
    if all(isinstance(v, str) for v in values):
        values.sort()
    return "(" + f" {op} ".join(map(readable, values)) + ")"


def difference(path, src, revised):
    chunks = difflib.unified_diff(src.splitlines(True), revised.splitlines(True),
                                  fromfile=str(path), tofile=str(path) + " (suggested)")
    return "".join(line if line.endswith("\n") else line + "\n\\ No newline at end of file\n"
                   for line in chunks)


def suggest(match, proposal):
    names, nz = set(), set()
    for arg in match["args"].split(","):
        param = PARAM.fullmatch(arg)
        if not param or param[1] in names:
            return
        names.add(param[1])
        if param[2]:
            nz.add(param[1])
    original = tree(match["value"], names)
    evidence = []
    reduced = scalar.simplify(original, nz, evidence)
    if proposal:
        candidate = tree(proposal[0].split("\n    return ", 1)[1].strip(), names)
        if scalar.cost(candidate) < scalar.cost(reduced):
            reduced = candidate
    before, after = scalar.cost(original), scalar.cost(reduced)
    if after >= before:
        return
    expr = readable(reduced)
    if isinstance(reduced, tuple):
        expr = expr[1:-1]
    # Check exactly the expression we will write. In particular an exact
    # division needs a fresh witness under this declaration's assumptions.
    reduced = tree(expr, names)
    if scalar.cost(reduced) != after:
        return
    if isinstance(original, tuple) and original[0] in ("/", "%"):
        op, left, divisor = original
        guard = scalar.strict(divisor, nz)
        if not guard:
            return
        if op == "%":
            if reduced != 0:
                return
            quotient = next((s["quotient"] for s in reversed(evidence)
                             if s["rule"] == "exact multiple"), None)
            if quotient is None:
                return
            quotient = tree(quotient, names)
        else:
            quotient = reduced
        proof = scalar.prove_identity(left, ("*", quotient, divisor))
        proof.update(rule="exact multiple", guard=guard)
        code = "RAP102"
    else:
        proof = scalar.prove_identity(original, reduced)
        proof.update(rule="integer polynomial")
        code = "RAP101"
    return dict(code=code, function=match["name"], before=match["value"], after=expr,
                cost_before=before, cost_after=after, evidence=proof,
                message=f"Simplify {match['name']} from {before} to {after} weighted operations.")


def replace_checked(path, data, revised, info):
    backup = path.with_name(path.name + ".bak")
    with locked(path.parent):
        def unchanged():
            latest = path.lstat()
            need(stat.S_ISREG(latest.st_mode) and latest.st_nlink == 1
                 and latest.st_uid == os.getuid() and os.path.samestat(latest, info)
                 and latest.st_mode == info.st_mode and path.read_bytes() == data,
                 "source changed or is not an owned, unshared regular file")

        unchanged()
        with tempfile.TemporaryDirectory(dir=path.parent) as folder:
            temp = Path(folder) / "revised"
            temp.write_bytes(revised)
            temp.chmod(info.st_mode & 0o777)
            old = Path(folder) / "original"
            old.write_bytes(data)
            old.chmod(0o600)
            # An existing backup (including a symlink) is never overwritten.
            os.link(old, backup)
            unchanged()
            os.replace(temp, path)
    return str(backup)


def lint_file(path, budget=0, fix=False):
    info = path.lstat()
    need(stat.S_ISREG(info.st_mode) and 0 < info.st_size <= 262144, "expected a regular Raptor file")
    raw = path.read_bytes()
    src = raw.decode()
    admit(src)
    findings, history = [], {}
    proposal = None
    # Use only a compatible default build history. Re-derive any selected
    # expression from the original, never from cached replacement text.
    matches = list(RETURN.finditer(src))
    if len(matches) == 1 and src.rstrip() == matches[0][0]:
        opts = dict(profile="auto", incremental=False, original=False)
        req = request([path], opts)
        need(req["sources"] == [digest(raw)], "source changed during lint")
        search.choose([path], req, Cache(), budget, history)
        if history["best"]:
            proposal = polynomial.explore(src, history["best"])

    parts, pos = [], 0
    for match in matches:
        try:
            item = suggest(match, proposal)
        except (SyntaxError, ValueError, RecursionError):
            continue
        if item:
            start, end = match.span("value")
            parts.extend([src[pos:start], item["after"]])
            pos = end
            item.update(line=src.count("\n", 0, start) + 1, column=start - src.rfind("\n", 0, start))
            findings.append(item)
    revised = "".join([*parts, src[pos:]])
    if findings:
        admit(revised)
    diff = difference(path, src, revised)
    result = dict(file=str(path), sha256=digest(raw), findings=findings, diff=diff,
                  optimization=history, applied=False)
    if fix and findings:
        result.update(backup=replace_checked(path, raw, revised.encode(), info), applied=True,
                      revised_sha256=digest(revised.encode()))
    return result
