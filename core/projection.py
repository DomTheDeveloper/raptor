"""Lower an exact, total projection directly into a caller-owned GMP slot."""

import re


def lower(src, cpp):
    # Only a single unconstrained integer or nonzero integer parameter list,
    # one return, no I/O, no fixed-width semantics, no extra requires/ensures.
    m = re.fullmatch(
        r"(?:(?:halt|mayhalt|finite|open) +)?def +\w+\(([^()]+)\) *-> *int:\n +return +([a-zA-Z_]\w*)\s*", src, re.ASCII
    )
    if not m:
        return cpp, None
    names = []
    guards = []
    for j, raw in enumerate(m[1].split(",")):
        decl = re.fullmatch(r" *([a-zA-Z_]\w*) *: *(nonzero +)?int *", raw, re.ASCII)
        if not decl:
            return cpp, None
        names.append(decl[1])
        if decl[2]:
            guards.append(j)
    if len(set(names)) != len(names) or m[2] not in names:
        return cpp, None
    ix = names.index(m[2])
    params = ", ".join("const Z &v" + str(i) for i in range(len(names)))
    start = "static Answer raptor_run(" + params + ") {"
    end = "int main(int argc, char **argv) {"
    if cpp.count(start) != 1 or cpp.count(end) != 1:
        return cpp, None
    a = cpp.index(start)
    b = cpp.index(end)
    if a >= b:
        return cpp, None
    body = [start]
    body.extend(f'    if (v{i} == 0) return bad("Invalid");' for i in guards)
    body += [
        "    return good(v" + str(ix) + ");",
        "}",
        "static inline Tag raptor_run_into(" + params + ", Z& destination) {",
    ]
    body.extend(f'    if (v{i} == 0) return "Invalid";' for i in guards)
    body += [
        f"    mpz_set(destination.get_mpz_t(), v{ix}.get_mpz_t());",
        "    return {};",
        "}",
    ]
    return cpp[:a] + "\n".join(body) + "\n" + cpp[b:], dict(
        rule="direct exact projection", parameter=ix, nonzero=guards
    )
