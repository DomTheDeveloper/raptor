"""Check the public diagnostics and the executable behavior of the examples."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
EXAMPLES = ROOT / "examples/safety"


def invoke(*args, status=0):
    p = subprocess.run([sys.executable, ROOT/"raptor", *args], text=True,
                       capture_output=True, timeout=120)
    assert p.returncode == status, (args, p)
    return p


def evaluate(source, values, value=None, error=None):
    result = invoke("run", source, "--args", json.dumps(values), status=int(error is not None))
    assert result.stdout == ("" if error else f"{value}\n"), result
    assert result.stderr == (error+"\n" if error else ""), result


def test(work):
    divide = EXAMPLES/"divide.rap"
    guarded = EXAMPLES/"guarded.rap"
    recover = EXAMPLES/"recover.rap"
    check = json.loads(invoke("check", divide).stdout)
    assert check["termination"] == "halt" and check["fallible"]
    assert check["errors"] == ["DivideByZeroError"]
    assert json.loads(invoke("check", recover).stdout)["errors"] == []
    cert = json.loads(invoke("certify", guarded).stdout)
    assert cert["ok"] and cert["source_sha256"] == hashlib.sha256(guarded.read_bytes()).hexdigest()
    assert int(cert["witnesses"][0]["inputs"]["b"]) != 0
    assert json.loads(invoke("certify", divide, status=1).stdout)["code"] == "EffectsError"

    rejected = work/"invalid.rap"
    rejected.write_text("def divide(x, y):\n    return x / y\n")
    result = invoke("check", rejected, status=1)
    assert "DivideByZeroError at line 2" in result.stderr and "ledger" not in result.stderr
    assert "require y != 0" in result.stderr
    rejected.write_text(divide.read_text()+"\ndef use(a, b):\n    divide(a, b)\n    return 7\n")
    assert "DivideByZeroError at line 7" in invoke("check", rejected, status=1).stderr

    evaluate(divide, [12, 3], value=4)
    evaluate(divide, [12, 0], error="DivideByZeroError")
    evaluate(guarded, [12, 0], error="InvalidError")
    evaluate(recover, [12, 3, 9], value=4)
    evaluate(recover, [12, 0, 9], value=9)
    # The short spelling must preserve independent bounds even on unused inputs.
    bounded = work/"bounded.rap"
    bounded.write_text("def first(x, y):\n    require 2 < x < 44\n"
                       "    require 11 <= y <= 4_294_967_295\n    return x\n")
    exe = work/"first"
    invoke("build", bounded, "-o", exe)
    for a, b in [(2,11), (3,11), (43,2**32-1), (44,11), (3,10), (3,2**32), (3,2**64+11)]:
        p = subprocess.run([exe, str(a), str(b)], text=True, capture_output=True, timeout=10)
        expected = (0, f"{a}\n", "") if 3 <= a <= 43 and 11 <= b < 2**32 else (1, "", "InvalidError\n")
        assert (p.returncode, p.stdout, p.stderr) == expected, (a, b, p)
    print("PASS checked source interface, certification, native errors, fallback and input limits")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    with tempfile.TemporaryDirectory() as directory:
        test(Path(directory))
