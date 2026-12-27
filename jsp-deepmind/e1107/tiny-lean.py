"""将各行常和证书写成 Lean 表；无需信任搜索与生成器。"""
import runpy
def row(data):
    return '⟨'+','.join(map(str,data))+'⟩'
def emit(name,out):
    keys=sorted(out)
    with open(name+'.lean','w') as f:
        print('import SixCheck\nimport Finite\nnamespace Erdos1107.Flex.Chart.'+name+'\nopen Nat\nset_option maxRecDepth 4096\nset_option maxHeartbeats 6000000',file=f)
        print('def packs : List Pack := [',file=f)
        for m in keys:
            _,D,l,data=out[m]
            print('  ⟨%d,%d,%d,\n    '%(m,D,l)+',\n    '.join(map(row,data))+'⟩'+(',' if m!=keys[-1] else ']'),file=f)
        print('def roots : List ℕ :=',keys,file=f)
        bound=max(out[m][1] for m in keys)
        print('theorem accept : packs.all (checked '+str(bound)+') := by decide +kernel',file=f)
        print('theorem lift {m H : ℕ} (hm : m ∈ roots) (hH : '+str(bound)+'≤H) :',file=f)
        print('    ¬SumOfRPowerful 3 m ∧ PositiveFour (m*H^6) := by',file=f)
        print('  have h : ∀ n ∈ roots, n≤10000 ∧ n ∈ gaps3 := by decide +kernel',file=f)
        print('  obtain ⟨hl,hg⟩ := h m hm',file=f)
        print('  have e : packs.map Pack.m=roots := by decide +kernel',file=f)
        print('  exact ⟨fun h => (exact_10000 m hl).mp h hg,covered accept (e.symm ▸ hm) hH⟩',file=f)
        print('#print axioms accept\n#print axioms lift\nend Erdos1107.Flex.Chart.'+name,file=f)
if __name__=='__main__':emit('TinySix',runpy.run_path('tiny-rows.py')['load']())
