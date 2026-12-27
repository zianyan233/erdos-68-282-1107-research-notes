"""当前目录 Lean 核验：重编译，保留退出码、原始输出、哈希、公理检查。"""
import argparse, datetime, graphlib, hashlib, re, subprocess, sys, time
from pathlib import Path

ap = argparse.ArgumentParser()
ap.add_argument("--check",action="store_true",help="只复核重放快照的哈希和公理报告")
args = ap.parse_args()
def now():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
def digest(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def need(v, name):
    if not v: raise SystemExit("FAIL " + name)
def run(command):
    line=now()+" $ "+" ".join(command)
    print(line,flush=True)
    r = subprocess.run(command,capture_output=True)
    report.write((line+"\n").encode()+b"[stdout]\n"+r.stdout+b"[stderr]\n"+r.stderr+(f"[exit {r.returncode}]\n").encode())
    report.flush()
    if r.returncode:
        print(r.stdout.decode()+r.stderr.decode(),file=sys.stderr)
        raise SystemExit(r.returncode)
    return r.stdout+r.stderr
def audit(src, log):
    data=log.read_text()
    need(not re.search(r"\b(?:warning|error):",data), str(log)+": diagnostics")
    ax=re.findall(r"depends on axioms:\s*\[([^\]]*)\]",data)
    need(len(ax)==len(re.findall(r'^#print axioms\b',src,re.M)) and len(ax)>0,str(log)+": count")
    for line in ax:
        names={i.strip() for i in line.split(",")}
        need(names<={"propext","Classical.choice","Quot.sound"},str(log)+": "+line)
    return len(ax)
files={p.stem:p for p in sorted(Path(".").glob("*.lean")) if p.name!="Check.lean"}
need("Local" in files,"Local.lean")
graph={}
names={}
for n,f in files.items():
    src=f.read_text()
    need(not re.search(r'\b(?:sorry|admit|sorryAx|axiom|native_decide)\b',src),f.name+": forbidden")
    imports=re.findall(r'^import\s+([.\w]+)',src,re.M)
    need(all(x in files or x.startswith("Mathlib.") or x=="FormalConjecturesForMathlib.Data.Nat.Full"
             for x in imports), f.name+": unexpected dependency")
    graph[n]=[x for x in imports if x in files]
    names[n]=(f,Path(n.lower()+".log"),Path(n+".olean"))
order=list(graphlib.TopologicalSorter(graph).static_order())
nax=0
manifest=Path("replay.sha256")
if args.check:
    old={s[66:]:s[:64] for s in manifest.read_text().splitlines()}
    for n in order:
        src,log,obj=names[n]
        nax+=audit(src.read_text(),log)
        for f in names[n]: need(old.get(f.name)==digest(f),f.name)
    for path,h in old.items(): need(digest(path)==h,path)
    print(f"OK: {len(files)} files, {nax} axiom reports, {len(old)} hashes. Manifest check, not a new build.")
    sys.exit(0)
start=time.monotonic()
with open("replay.log","wb") as report:
    version=run(["./lean-one.sh","--version"]).decode().strip()
    need("4.36.0" in version,version)
    print(version,flush=True)
    sha={f.name:digest(f) for f in files.values()}
    for n in order:
        src,log,obj=names[n]
        data=run(["./lean-one.sh","-o",obj.name,src.name])
        need(digest(src)==sha[src.name],src.name+" changed")
        log.write_bytes(data)
        nax+=audit(src.read_text(),log)
        for f in (log,obj): sha[f.name]=digest(f)
    for f in ("lean-one.sh","replay.py","replay.sh"):
        sha[f]=digest(f)
    msg=f"{now()} OK: {len(files)} files; {nax} axiom reports; -j1; no warnings; {time.monotonic()-start:.1f}s"
    print(msg)
    report.write((msg+"\n").encode())
sha["replay.log"]=digest("replay.log")
manifest.write_text("".join(sha[k]+"  "+k+"\n" for k in sorted(sha)))
