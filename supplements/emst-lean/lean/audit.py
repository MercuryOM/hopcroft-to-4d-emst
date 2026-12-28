"""Fresh single-worker build and Lean kernel replay. Run python -B audit.py."""
import sys
sys.dont_write_bytecode = True
from dev import locked,root,bin,pkgs,paths,build,environment,sp
import tempfile,shutil,time,hashlib,json,re
if not __debug__: raise RuntimeError('run without -O')
sys.stdout.reconfigure(encoding='utf-8')
start=time.monotonic()
mods='Lift Gap Distinct TreeCut Partition Query Interface Solve Top Records Average Rates ProductMean Meter Randomized'.split()
names=['EM.'+n for n in '''score_zero keep scale_inc disk identity estimates gap distinct
exchange any_tree scan_ok query_size exists_optimal oracle_consistent tree_linear scan_iff
lower upper covers all_pairs childNE child_sub scan_work shrink_size
walk solve root_size decode_ok reduction iff_found harmonic_lt record_bound average_wins calls_bound
avg_lt recurrence_step marginal record_cost joint_cost invoice_bound invoice_total
absorb transfer_big transfer_little budget_recur simulate randomized_reduction'''.split()]
def sha(f):
 with f.open('rb') as stream:return hashlib.file_digest(stream,'sha256').hexdigest()
files=[m+'.lean' for m in mods]+['dev.py','audit.py','lean-toolchain','dependencies.json']
def hashes(base):return {n:sha(base/n) for n in files}
d=root/'evidence';d.mkdir(exist_ok=True)
work=root/'isolated'
work.mkdir(exist_ok=True)
out=type(root)(tempfile.mkdtemp(dir=work,prefix='run-'))
print(out,flush=True)
manifest=hashes(root)
for f in files:shutil.copyfile(root/f,out/f)
assert hashes(out)==manifest
def run(args,**kw):return sp.run([bin/args[0],*args[1:]],cwd=out,env=environment(out),check=True,**kw)
def rev(p):
 r=sp.run(['git','-C',str(p),'rev-parse','HEAD'],capture_output=True)
 return r.stdout.decode().strip() if not r.returncode else 'no git metadata'
report=dict(version=run(['lean.exe','--version'],capture_output=True).stdout.decode().strip(),
 tools={f:sha(bin/f) for f in ['lean.exe','leanexport.exe','leanchecker.exe']},sources=manifest,
 deps={name:rev(pkgs/name) for name in locked},imports={},targets=names,
 isolated=out.name,build={})
assert report['deps']==locked,report['deps']
assert '4b0b4e960f459d46bcc702df65fcda065cba602f' in report['version']
assert report['deps']['mathlib']=='c27054354a5b5b5c99b64672e14ffaab7d8ba28b'
def save():
 (d/'audit.json').write_text(json.dumps(report,indent=2,ensure_ascii=False),encoding='utf8')
def compile_file(m):
 t=time.monotonic()
 r=build(out,m)
 s=r.stdout.decode()
 (out/(m+'.log')).write_bytes(r.stdout)
 print(m,r.returncode,round(time.monotonic()-t,1),flush=True)
 if r.returncode or re.search(r'warning:|error:|sorryAx|ofReduceBool|trustCompiler',s):
  print(s[:3000]);raise RuntimeError(m)
 report['build'][m]=sha(out/(m+'.olean'))
 return s
for m in mods:
 s=(out/(m+'.lean')).read_text(encoding='utf8')
 assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|bv_decide|run_cmd|elab|extern|implemented_by|opaque)\b|#(eval|exit)|skipKernelTC',s)
 imps=re.findall(r'^import\s+(\S+)',s,re.M)
 assert all(i in report['build'] or i.startswith('Mathlib.') for i in imps)
 report['imports'][m]=imps
 compile_file(m)
check='import Randomized\nimport Interface\nset_option pp.proofs false\n'+''.join(
 '#check '+n+'\n#print axioms '+n+'\n' for n in names)
(out/'Inspect.lean').write_text(check,encoding='utf8')
s=compile_file('Inspect')
(d/'types-axioms.log').write_text(s,encoding='utf8')
ax={n:a.split(', ') for n,a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",s)}
for n in re.findall(r"'([^']+)' does not depend on any axioms",s):ax[n]=[]
assert set(ax)==set(names),set(names)-set(ax)
assert all(set(a)<={'Classical.choice','propext','Quot.sound'} for a in ax.values())
report['axioms']=ax
save()
# Diagnostic runs separately from proof objects and is never imported.
(out/'Modules.lean').write_text('import Inspect\nopen Lean in\nrun_cmd do\n  for m in (← getEnv).header.moduleNames do\n    IO.println m\n',encoding='utf8')
listing=run(['lean.exe','-j1','Modules.lean'],capture_output=True).stdout.decode().splitlines()
content=[]
for name in listing:
 rel=name.replace('.','/')+'.olean'
 hits=[p/rel for p in [out,*paths,bin.parent/'lib/lean'] if (p/rel).exists()]
 assert len(hits)==1,(name,hits)
 content.append(sha(hits[0])+'  '+name)
assert {'Randomized','Interface','Inspect'} <= set(listing)
(d/'modules.sha256').write_text('\n'.join(sorted(content))+'\n',encoding='utf8')
report['modules']=len(listing)
report['manifest']=sha(d/'modules.sha256')
assert manifest==hashes(root)==hashes(out)
save()
proof=out/'proof.jsonl'
with proof.open('wb') as f,(d/'export.log').open('wb') as log:
 run(['leanexport.exe','Inspect','--',*names],stdout=f,stderr=log)
report.update(exportBytes=proof.stat().st_size,exportSHA256=sha(proof))
print('export',report['exportBytes'],flush=True)
save()
with (d/'replay.log').open('wb') as log:
 replay=run(['leanchecker.exe','--from-export',str(proof)],stdout=log,stderr=sp.STDOUT)
assert manifest==hashes(root)==hashes(out)
report.update(replay='leanchecker.exe --from-export proof.jsonl',exitCode=replay.returncode,seconds=round(time.monotonic()-start,2))
save()
print('REPLAY OK',report['seconds'],flush=True)
if '--keep' not in sys.argv:proof.unlink()
