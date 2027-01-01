"""Differential tests for the execution policies in native pipeline images."""
import os, shutil, sqlite3, struct, subprocess as sp, tempfile
from pathlib import Path as P

def run(path, app, threads=4, invalid=False):
    outputs=[]
    for root in ('reference','bin'):
        result=sp.run([f'{root}/{app}-native',path],capture_output=True,
                      env=dict(os.environ,RAPTOR_THREADS=str(threads)),timeout=45)
        assert result.returncode==(3 if invalid else 0),result.stderr
        outputs.append(result.stdout)
    assert outputs[0]==outputs[1],(path,app,threads)


def check(d):
    image=P('raptor/verified/io/sql.rti').read_bytes()
    offset=struct.unpack_from('<I',image,16)[0]
    assert image[:8]==b'RIMAGE03'
    asm=d/'fold.S'
    asm.write_text(f'.text\n.p2align 5\n.globl raptor_fold\nraptor_fold:\n.incbin "bin/sqlite-native",{offset},448\n.section .note.GNU-stack,"",@progbits\n')
    sp.run(['gcc','-O2','labs/foldcheck.c',asm,'-o',d/'fold'],check=True)
    sp.run([d/'fold'],check=True)

    path=d/'sparse.db'
    shutil.copyfile('work/tiles.db',path)
    db=sqlite3.connect(path)
    db.execute('UPDATE tiles SET rowid=? WHERE rowid=1',(-2**63,))
    db.execute('UPDATE tiles SET rowid=? WHERE rowid=2',(2**63-1,))
    db.execute('DELETE FROM tiles WHERE rowid%7=0')
    db.commit()
    for n in (1,2,3,4):
        run(path,'sqlite',n)
    db.execute('UPDATE tiles SET batch=-1 WHERE rowid=?',(-2**63,))
    db.commit()
    run(path,'sqlite',invalid=True)
    db.execute('UPDATE tiles SET batch=1 WHERE batch=-1')
    db.execute('ALTER TABLE tiles RENAME TO original')
    db.execute('CREATE TABLE tiles(batch INTEGER,a BLOB,b BLOB,_RoWiD_ INTEGER)')
    db.execute('INSERT INTO tiles SELECT batch,a,b,NULL FROM original')
    db.commit()
    run(path,'sqlite')
    db.execute('ALTER TABLE tiles RENAME TO stored')
    db.execute('CREATE VIEW tiles AS SELECT batch,a,b FROM stored')
    db.commit()
    run(path,'sqlite')
    db.close()
    print('PASS sparse signed rowid extremes, invalid partition, shadowed rowid and view')

    # Equal-size packets, changes to either frame, order changes, and hits.
    video=d/'changes.mkv'
    plane=3840*2160
    with (d/'frames.gray').open('wb') as f:
        for sample in (8,40,8,40,8,100,8,100,40,8,40,8,77,8):
            f.write(bytes([sample])*plane)
    sp.run(['ffmpeg','-v','error','-nostdin','-f','rawvideo','-s','3840x2160',
            '-pix_fmt','gray','-i',d/'frames.gray','-c:v','png','-pred','up',
            '-threads','1','-y',video],check=True)
    for n in (1,2,3,4):
        run(video,'video',n)
    print('PASS repeated packets, one-plane changes and pair permutations')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Python assertions required')
    with tempfile.TemporaryDirectory(dir='work') as folder:
        check(P(folder))
