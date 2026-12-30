"""One build per input line, with the same source, plan and receipt checks."""

import json
import subprocess
import sys

from . import plugins
from .build import build, compiler_hash
from .plan import ROOT, dumps, need


class Front:
    def __init__(self, job, code):
        self.job = job
        self.code = code
        self.drivers = {}

    def send(self, request):
        self.job.stdin.write(dumps(request) + b"\n")
        self.job.stdin.flush()
        line = self.job.stdout.readline()
        need(line, "compiler worker exited")
        result = json.loads(line)
        need("failure" not in result, result.get("failure", "compiler failed"))
        return result


def watch(files, dest, opts, rebuild, budget=0, no_cache=False, **publishing):
    code = compiler_hash()
    with subprocess.Popen(
        ["node", ROOT / "core/front.js", *plugins.flags(), "--watch"],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE,
    ) as job:
        worker = Front(job, code)
        try:
            while True:
                try:
                    report = {}
                    c, status = build(files, dest, opts, rebuild, worker=worker,
                                      budget=budget, no_cache=no_cache, report=report, **publishing)
                    response = dict(status=status, artifact=str(dest), sha256=c["binary"],
                                    abi=c["ir"]["abi"], profile=c["ir"]["profile"], **report)
                except (ValueError, OSError, RuntimeError) as error:
                    response = dict(status="error", error=str(error))
                print(json.dumps(response), flush=True)
                if job.poll() is not None or not sys.stdin.readline():
                    return
        finally:
            if job.poll() is None:
                job.terminate()
