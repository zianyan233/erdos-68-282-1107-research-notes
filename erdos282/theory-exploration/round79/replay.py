# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.
"""Print a JSON ledger without writing to the source tree."""
from pathlib import Path
import hashlib,json,subprocess,sys
base=Path(__file__).resolve().parent.parent
ledger=[]
sources=['round35/r35-O/report.md','round35/r35-X/report.md','round37/r37-X/report.md','round38/r38-O/report.md','round38/r38-X/lifting.md','round38/r38-X/report.md','../../math-sprint-20261215/sync-erdos282-square-greedy-notes/docs/THEORY_REPORT.md']
sources+=['round39/r39-X/report.md','round39/r39-O/report.md','../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/THEORY_REPORT.md','../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/R2_GROWTH.md']
sources+=['round40/r40-O/report.md','round40/r40-X/report.md','round40/r40-X/split.md']
sources+=['round41/r41-O/report.md','round41/r41-X/report.md','round41/r41-X/fixed.md']
sources+=['round27/r27-O/report.md','round28/r28-O/report.md','round42/r42-O/report.md','round42/r42-X/lift.md','round42/r42-X/report.md','round42/r42-X/returns.md']
sources+=['round43/r43-O/report.md','round43/r43-X/report.md','round43/r43-redteam/report.md','round43/README.md']
sources+=['round22/r22-X/report.md','round44/r44-O/report.md','round44/r44-X/report.md',
          'round44/r44-redteam/report.md','round44/README.md']
sources+=['round45/r45-O/report.md','round45/r45-X/report.md',
          'round45/r45-redteam/report.md','round45/README.md']
sources+=['round46/r46-O/report.md','round46/r46-O/model.md','round46/r46-X/report.md',
          'round46/r46-X/local.md','round46/r46-X/transfer.md','round46/r46-redteam/report.md','round46/README.md']
sources+=['round47/r47-O/report.md','round47/r47-X/report.md','round47/r47-X/binary.md',
          'round47/r47-redteam/report.md','round47/README.md']
sources+=['round48/r48-O/report.md','round48/r48-O/alignment.md','round48/r48-X/report.md',
          'round48/r48-X/character.md','round48/r48-redteam/report.md','round48/README.md']
sources+=['round49/r49-O/report.md','round49/r49-X/report.md','round49/r49-X/balance.md',
          'round49/r49-redteam/report.md','round49/README.md']
sources+=sorted(str(f.relative_to(base)) for f in (base/'round50').rglob('*.md'))
sources+=sorted(str(f.relative_to(base)) for f in (base/'round51').rglob('*.md'))
sources+=['round24/r24-X/report.md']
sources+=sorted(str(f.relative_to(base)) for f in (base/'round52').rglob('*.md'))
sources+=['round18/r18-X/report.md']
sources+=sorted(str(f.relative_to(base)) for f in (base/'round53').rglob('*.md'))
sources+=sorted(str(f.relative_to(base)) for f in (base/'round54').rglob('*.md'))
sources+=sorted(str(f.relative_to(base)) for f in (base/'round55').rglob('*.md'))
sources+=sorted(str(f.relative_to(base)) for f in (base/'round56').rglob('*.md'))
sources+=sorted(str(f.relative_to(base)) for f in (base/'round57').rglob('*.md'))
sources+=sorted(str(f.relative_to(base)) for f in (base/'round58').rglob('*.md'))
sources+=['../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/docs/R2_AUDIT.md']
sources+=sorted(str(f.relative_to(base)) for f in (base/'round59').rglob('*.md'))
sources+=sorted(str(f.relative_to(base)) for f in (base/'round60').rglob('*.md'))
sources+=sorted(str(f.relative_to(base)) for f in (base/'round61').rglob('*.md'))
sources+=sorted(str(f.relative_to(base)) for f in (base/'round62').rglob('*.md'))
sources+=sorted(str(f.relative_to(base)) for f in (base/'round63').rglob('*.md'))
sources+=['round63/r63-O/local.py']
sources+=sorted(str(f.relative_to(base)) for f in (base/'round64').rglob('*.md'))
sources+=sorted(str(f.relative_to(base)) for f in (base/'round65').rglob('*.md'))
sources+=sorted(str(f.relative_to(base)) for f in (base/'round66').rglob('*.md'))
sources+=sorted(str(f.relative_to(base)) for f in (base/'round67').rglob('*.md'))
sources+=['round13/r13-X/report.md','round15/r15-X/report.md','../../math-sprint-20261215/sync-erdos282-odd-greedy-notes/updates/2026-12-22/global-prime-inventory-and-attacks/prime-factorization-rigidity.md']
sources+=sorted(str(f.relative_to(base)) for f in (base/'round68').rglob('*.md'))
sources+=sorted(str(f.relative_to(base)) for f in (base/'round69').rglob('*.md'))
sources+=sorted(str(f.relative_to(base)) for f in (base/'round70').rglob('*.md'))
sources+=sorted(str(f.relative_to(base)) for f in (base/'round71').rglob('*.md'))
sources+=sorted(str(f.relative_to(base)) for f in (base/'round72').rglob('*.md'))
sources+=sorted(str(f.relative_to(base)) for f in (base/'round73').rglob('*.md'))
sources+=sorted(str(f.relative_to(base)) for f in (base/'round74').rglob('*.md'))
sources+=sorted(str(f.relative_to(base)) for f in (base/'round75').rglob('*.md'))
sources+=sorted(str(f.relative_to(base)) for f in (base/'round76').rglob('*.md'))
sources+=sorted(str(f.relative_to(base)) for f in (base/'round77').rglob('*.md'))
sources+=sorted(str(f.relative_to(base)) for f in (base/'round78').rglob('*.md'))
sources+=sorted(str(f.relative_to(base)) for f in (base/'round79').rglob('*.md'))
inputs={n:hashlib.sha256((base/n).read_bytes()).hexdigest() for n in sources}
for name in ('round78/r78-redteam/two.py',
             'round78/r78-redteam/exit.py',
             'round79/r79-O/raw.py',
             'round79/r79-X/inverse.py',
             'round79/r79-redteam/grid.py',
             'round79/r79-redteam/centres.py'):
    cmd=[sys.executable,'-B',name]
    p=subprocess.run(cmd,cwd=base,capture_output=True,text=True,timeout=180)
    ledger.append(dict(cmd=cmd,sha256=hashlib.sha256((base/name).read_bytes()).hexdigest(),
                       stdout=p.stdout,stderr=p.stderr,exit=p.returncode))
print(json.dumps(dict(dependencies=inputs,runs=ledger),ensure_ascii=False,indent=2))
sys.exit(int(any(r['exit'] or r['stderr'] for r in ledger)))
