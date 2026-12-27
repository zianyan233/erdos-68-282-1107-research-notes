# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Print a JSON ledger without writing to the source tree."""
from pathlib import Path
import hashlib,json,subprocess,sys
base=Path(__file__).resolve().parent.parent
ledger=[]
upstream="../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/verification/experiments/r2_jump_graph.py"
inputs={upstream:hashlib.sha256((base/upstream).read_bytes()).hexdigest()}
for name in (upstream,'round24/r24-redteam/audit_x.py','round27/r27-O/links.py',
             'round27/r27-redteam/audit_o.py','round28/r28-O/turn.py','round28/r28-O/bridge.py',
             'round28/r28-X/split.py','round28/r28-X/polynomial.py','round28/r28-redteam/cross.py',
             'round28/r28-redteam/audit_turn.py','round28/r28-redteam/audit_x.py'):
    cmd=[sys.executable,'-B',name]
    p=subprocess.run(cmd,cwd=base,capture_output=True,text=True,timeout=180)
    ledger.append(dict(cmd=cmd,sha256=hashlib.sha256((base/name).read_bytes()).hexdigest(),
                       stdout=p.stdout,stderr=p.stderr,exit=p.returncode))
print(json.dumps(dict(dependencies=inputs,runs=ledger),ensure_ascii=False,indent=2))
sys.exit(int(any(r['exit'] or r['stderr'] for r in ledger)))
