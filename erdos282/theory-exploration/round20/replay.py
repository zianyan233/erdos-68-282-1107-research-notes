# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Print a JSON ledger without writing to the source tree."""
from pathlib import Path
import hashlib,json,subprocess,sys
base=Path(__file__).resolve().parent.parent
ledger=[]
inputs={n:hashlib.sha256((base/n).read_bytes()).hexdigest() for n in ("../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/updates/2026-12-21/atg-witt-jets-and-carries/experiments/residues.py",)}
for name in ('round19/r19-X/budget.py','round19/r19-redteam/audit_x.py','round19/r19-O/cover.py',
             'round20/r20-X/budget.py','round20/r20-O/portrait.py',
             'round20/r20-redteam/audit_x.py','round20/r20-redteam/audit_o.py'):
    cmd=[sys.executable,'-B',name]
    p=subprocess.run(cmd,cwd=base,capture_output=True,text=True,timeout=180)
    ledger.append(dict(cmd=cmd,sha256=hashlib.sha256((base/name).read_bytes()).hexdigest(),
                       stdout=p.stdout,stderr=p.stderr,exit=p.returncode))
print(json.dumps(dict(dependencies=inputs,runs=ledger),ensure_ascii=False,indent=2))
sys.exit(int(any(r['exit'] or r['stderr'] for r in ledger)))
