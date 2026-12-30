#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 raptor emit-rtl examples/dot-rom.rap -o "$tmp/core.v"
cp tests/fusion/score.v "$tmp/"
cd "$tmp"
# Use arbitrary initial registers. Check the first registered answer.
yosys -p 'read_verilog core.v score.v; prep -top verify_score -flatten; memory_map; opt; sat -verify -seq 2 -prove same 1 -prove-skip 1 -show x -show same'
yosys -p 'read_verilog core.v; synth_ice40 -top raptor_core -json core.json; stat'
