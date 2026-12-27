# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Print a JSON ledger without writing to the source tree."""
from pathlib import Path
import hashlib,json,subprocess,sys
base=Path(__file__).resolve().parent.parent
ledger=[]
sources=['round35/r35-O/report.md','round35/r35-X/report.md','round37/r37-X/report.md','round38/r38-O/report.md','round38/r38-X/lifting.md','round38/r38-X/report.md','../../math-sprint-20261215/sync-erdos282-square-greedy-notes/docs/THEORY_REPORT.md']
inputs={n:hashlib.sha256((base/n).read_bytes()).hexdigest() for n in sources}
for name in ('round37/r37-X/grid.py','round37/r37-X/words.py','round38/r38-O/payment.py',
             'round38/r38-O/threshold.py','round38/r38-X/lift.py','round38/r38-redteam/audit_o.py',
             'round38/r38-redteam/audit_lift.py','round38/r38-redteam/audit_grid.py'):
    cmd=[sys.executable,'-B',name]
    p=subprocess.run(cmd,cwd=base,capture_output=True,text=True,timeout=180)
    ledger.append(dict(cmd=cmd,sha256=hashlib.sha256((base/name).read_bytes()).hexdigest(),
                       stdout=p.stdout,stderr=p.stderr,exit=p.returncode))
print(json.dumps(dict(dependencies=inputs,runs=ledger),ensure_ascii=False,indent=2))
sys.exit(int(any(r['exit'] or r['stderr'] for r in ledger)))
