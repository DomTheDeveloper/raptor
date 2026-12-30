"""Synthesize/place/route an RTL core behind a small serial test interface.

This produces an unconstrained development bitstream for an iCE40UP5K-SG48
package, NOT a board pinout or a physical board observation. Use a new output
directory if retaining the generated Verilog, netlist, report and bitstream.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]

def run(cmd, cwd, log):
    with (cwd / log).open('w') as f:
        subprocess.run(cmd, cwd=cwd, stdout=f, stderr=subprocess.STDOUT, check=True)

def placement(source, dest):
    dest.mkdir(parents=False, exist_ok=False)
    payload=json.loads(subprocess.check_output([
        'python3', ROOT/'raptor', 'emit-rtl', source, '-o', dest/'core.v']))
    if payload.get('backend') not in ('polynomial','ring-polynomial'):
        raise ValueError('Expected a structural core, not the legacy ROM interface')
    bits=payload['bits']
    total=sum(x['bits'] for x in payload['inputs'])
    off=0
    args=['clk']
    for p in payload['inputs']:
        args.append(f'rx[{off+p["bits"]-1}:{off}]')
        off+=p['bits']
    args.append('answer')
    recv=f'{{rx[{total-2}:0],serial_in}}' if total>1 else 'serial_in'
    send=f"{{1'b0,tx[{bits-1}:1]}}" if bits>1 else "1'b0"
    (dest/'serial.v').write_text(f"""module raptor_serial(
  input clk, input load, input serial_in, input capture, input shift,
  output serial_out);
  reg [{total-1}:0] rx;
  reg [{bits-1}:0] tx;
  wire [{bits-1}:0] answer;
  raptor_core core({','.join(args)});
  always @(posedge clk) begin
    if (load) rx <= {recv};
    if (capture) tx <= answer;
    else if (shift) tx <= {send};
  end
  assign serial_out = tx[0];
endmodule
""")
    run([os.environ.get('YOSYS','yosys'),'-p',
         'read_verilog core.v serial.v; synth_ice40 -dsp -top raptor_serial -json mapped.json; check -assert'],
        dest,'synth.log')
    run([os.environ.get('NEXTPNR','nextpnr-ice40'),'--up5k','--package','sg48',
         '--json','mapped.json','--asc','design.asc','--pcf-allow-unconstrained',
         '--freq','12','--seed','1','--report','timing.json'],dest,'place.log')
    run([os.environ.get('ICEPACK','icepack'),'design.asc','design.bin'],dest,'pack.log')
    data=json.loads((dest/'timing.json').read_text())
    summary=dict(core=payload,device='iCE40UP5K-SG48',seed=1,targetMHz=12,
                 fmax=data.get('fmax'),utilization=data.get('utilization'),
                 unconstrainedIO=True,physicalBoardTest=False,
                 bitstreamSha256=hashlib.sha256((dest/'design.bin').read_bytes()).hexdigest())
    (dest/'receipt.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps(summary,indent=2))

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source',type=Path)
    parser.add_argument('-o','--out',type=Path,required=True)
    args=parser.parse_args()
    placement(args.source.resolve(),args.out.resolve())
