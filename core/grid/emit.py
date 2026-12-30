"""Lower ordered FIFO graph IR to the validated odd grid ABI."""
import argparse
import importlib.util
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[1] / "mazes" / "src"
_spec = importlib.util.spec_from_file_location("grid_frontend", SOURCE / "frontend.py")
frontend = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(frontend)


def emit(src: str) -> str:
    ir = frontend.analyze(src)
    if (ir['capacity'], ir['degree']) != (128, 4) or ir['ops'] != frontend.CANONICAL_OPS:
        raise ValueError("grid lowering requires ordered FIFO Graph[128,4]")
    # Preserve Switchback's existing short certificates. Every miss enters
    # the same reverse wave implementation, independent of course data.
    probe = (SOURCE / "probe.c").read_text()
    assert probe.count("unsigned fury(") == 1
    prelude = (SOURCE / 'types.h').read_text().split('typedef struct { uint8_t pos')[0]
    probe = probe.replace('#include "types.h"', '').replace('unsigned fury(', 'unsigned raptor_grid(')
    probe = probe.replace('extern unsigned fresh_fire(const Graph*,unsigned,unsigned,uint8_t*);', '')
    probe = probe.replace('fresh_fire(', 'grid_wave(')
    return (f"/* Generated from ordered FIFO IR. Input SHA256 {ir['sha256']} */\n"
            + prelude.replace('#pragma once', '') + (HERE / 'wave.inc').read_text()
            + probe + (HERE / 'checked.inc').read_text())


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('source', type=Path)
    cli.add_argument('output', type=Path)
    args = cli.parse_args()
    args.output.write_text(emit(args.source.read_text()))
