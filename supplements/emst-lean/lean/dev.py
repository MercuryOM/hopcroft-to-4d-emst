import sys,os,pathlib,subprocess as sp
P=pathlib.Path
root=P(__file__).resolve().parent
bin=P(os.environ.get('EMST_BIN',P.home()/'.elan/toolchains/leanprover--lean4---v4.38.0-rc1/bin')).resolve()
pkgs=P(os.environ.get('EMST_PACKAGES',root/'.lake/packages')).resolve()
import json
locked=json.loads((root/'dependencies.json').read_text())
paths=[pkgs/name/'.lake/build/lib/lean' for name in sorted(locked)]
if not (bin/'lean.exe').is_file() or not (pkgs/'mathlib/.lake/build/lib/lean/Mathlib').is_dir():
 raise SystemExit('Set EMST_BIN and EMST_PACKAGES as documented in README.md.')
def environment(d):
 return dict(os.environ,LEAN_PATH=';'.join(map(str,[d]+paths)),TMP=str(d),TEMP=str(d),TMPDIR=str(d),LEAN_NUM_THREADS='1',PATH=str(bin)+';'+os.environ['PATH'])
def build(d,name):
 return sp.run([bin/'lean.exe','-j1','-s65536','-DautoImplicit=false','-o',name+'.olean',name+'.lean'],env=environment(d),cwd=d,stdout=sp.PIPE,stderr=sp.STDOUT)
if __name__=='__main__':
 for n in sys.argv[1:]:
  r=build(root,n)
  sys.stdout.buffer.write(r.stdout)
  if r.returncode:sys.exit(r.returncode)
