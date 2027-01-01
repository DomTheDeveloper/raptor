"""Differential tests for cold packet lookahead and the fallback path."""
import os
from pathlib import Path
import subprocess as sp
import tempfile


def output(root, args, workers=4):
    return sp.run([root+'/video-native',*args],capture_output=True,timeout=45,
                  env=dict(os.environ,RAPTOR_THREADS=str(workers)))


def check(d):
    # Both tracks contain valid grayscale PNG packets. Only the selected
    # track belongs in the output, so the speculative candidate list fails.
    base,fresh=Path('work/test.mkv'),Path('work/fresh.mkv')
    for first,second in [(base,fresh),(fresh,base)]:
        multi=d/'two.mkv'
        sp.run(['ffmpeg','-v','error','-nostdin','-i',first,'-i',second,
                '-map','0:v','-map','1:v','-disposition:v:0','default',
                '-disposition:v:1','0','-c','copy','-y',multi],check=True)
        reference=output('reference',[multi])
        assert reference.returncode==0
        assert reference.stdout==output('reference',[first]).stdout
        for workers in (1,2,3,4):
            actual=output('bin',[multi],workers)
            assert actual.returncode==0 and actual.stdout==reference.stdout
    print('PASS interleaved grayscale tracks, both selections and all worker limits')

    # Valid PNG bytes appended after the segment must not become frames.
    raw=fresh.read_bytes()
    begin=raw.index(b'\x89PNG\r\n\x1a\n')
    end=raw.index(b'IEND\xaeB\x60\x82',begin)+8
    extra=d/'trailing.mkv'
    for suffix in (raw[begin:end]*2, raw[begin:begin+11], raw[begin:begin+8]+b'\xff'*12):
        extra.write_bytes(raw+suffix)
        reference=output('reference',[extra])
        actual=output('bin',[extra])
        assert actual.returncode==reference.returncode==0
        assert actual.stdout==reference.stdout==output('reference',[fresh]).stdout
    print('PASS extra PNGs outside the selected stream, partial signature and oversized chunk')

    # A raw concatenation must never pass even though all PNGs are valid.
    extra.write_bytes(raw[begin:end]*2)
    actual=output('bin',[extra])
    assert actual.returncode==3 and not actual.stdout
    print('PASS valid PNG pairs without a Matroska container rejected before publication')

    args=['--batch',base,fresh,base,'work/long.mkv']
    reference=output('reference',args)
    actual=output('bin',args)
    assert actual.returncode==reference.returncode==0 and actual.stdout==reference.stdout
    print('PASS cold and warm batch ordering')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    with tempfile.TemporaryDirectory(dir='work') as folder:
        check(Path(folder))
