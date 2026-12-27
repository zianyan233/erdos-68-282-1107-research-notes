# SPDX-License-Identifier: LicenseRef-AllRightsReserved-NoClaude
# Copyright (c) 2026 Yuanhongde Wang (zianyan233). All rights reserved.

from pathlib import Path
import ast
source=Path(__file__).resolve().parents[4]/"math-sprint-20261215/sync-erdos282-odd-greedy-notes/updates/2026-12-21/atg-witt-jets-and-carries/experiments/residues.py"
words=ast.literal_eval(next(line.split('=',1)[1] for line in source.read_text().splitlines() if line.startswith("WORDS =")))
def menu(A,p):
    V=[set(range(1,p)) for _ in A]
    while True:
        U=[set() for _ in A]
        for j,a in enumerate(A):
            k=(j+1)%8
            for x in V[j]:
                if a%p:
                    y=x*(x+A[k])*pow(a,-1,p)%p
                    if y in V[k]:U[k].add(y)
                elif (x+A[k])%p==0:U[k].update(V[k])
        for j,a in enumerate(A):
            k=(j+1)%8
            U[j]={x for x in U[j] if (x*(x+A[k])*pow(a,-1,p)%p in V[k] if a%p else (x+A[k])%p==0)}
        if U==V:return U
        V=U
if __name__=='__main__':
    for i,A in enumerate(words):
        print(i,A)
        for p in range(2,42):
            if any(p%d==0 for d in range(2,p)) or all(x%p for x in A):continue
            def desc(j,v):
                c=A[(j+1)%8]
                sign='!' if any((2*x+c)%p==0 for x in v) else '*' if any((-x-c)%p in v for x in v) else ''
                return ','.join(map(str,sorted(v)))+sign
            print(p,' | '.join(desc(j,v) for j,v in enumerate(menu(A,p))))
