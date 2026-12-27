# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Print a JSON ledger without writing to the source tree."""
from pathlib import Path
import hashlib,json,subprocess,sys
base=Path(__file__).resolve().parent.parent
ledger=[]
inputs={n:hashlib.sha256((base/n).read_bytes()).hexdigest() for n in ("round15/r15-O/verify.py","round16/r16-redteam/audit_o.py")}
for name in ('round16/r16-X/words.py','round16/r16-redteam/audit_x.py','round16/r16-O/probe.py',
             'round17/r17-X/ledger.py','round17/r17-X/model.py','round17/r17-O/lag.py',
             'round17/r17-redteam/audit_x.py','round17/r17-redteam/audit_o.py'):
    cmd=[sys.executable,'-B',name]
    p=subprocess.run(cmd,cwd=base,capture_output=True,text=True,timeout=180)
    ledger.append(dict(cmd=cmd,sha256=hashlib.sha256((base/name).read_bytes()).hexdigest(),
                       stdout=p.stdout,stderr=p.stderr,exit=p.returncode))
print(json.dumps(dict(dependencies=inputs,runs=ledger),ensure_ascii=False,indent=2))
sys.exit(int(any(r['exit'] or r['stderr'] for r in ledger)))
