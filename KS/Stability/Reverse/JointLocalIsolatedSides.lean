import KS.Stability.Reverse.JointLocalIsolatedGrid
open Set
namespace KS.Stability

/-- Distinct incoming grid marks are outside the enlarged two-wing
physical band. Marks already stuck to the central one are harmless. -/
theorem reverse_joint_local_isolated_sides {j : Type*}
    (Z : j→ℝ) (active : j→Prop) {x c H h M δ travel L R T : ℝ}
    (hm : 0≤h*M) (dp : 0≤δ) (bp : 0≤travel) (rH : c≤H)
    (gap : h*M+δ+travel<c)
    (low : L≤x-H-h*M-δ-M*T) (high : x+H+h*M+δ+M*T≤R)
    (isolate : ∀ i,active i → Z i=x ∨ H+h*M+δ+travel< |Z i-x|) :
    ∀ q∈({(x+c,x+H),(x-H,x-c)} : Set (ℝ×ℝ)),
      L≤q.1-h*M-δ-M*T ∧ q.2+h*M+δ+M*T≤R ∧
      ∀ i,active i → Z i∉Icc (q.1-h*M-δ-travel) (q.2+h*M+δ+travel) := by
  intro q hq
  have cp : 0≤c := by linarith only [hm,dp,bp,gap]
  rcases Set.mem_insert_iff.mp hq with rfl|e
  · dsimp only [Prod.fst,Prod.snd]
    refine ⟨by linarith only [low,cp,rH],high,?_⟩
    intro i hi inside
    rcases isolate i hi with co|far
    · linarith only [co,inside.1,gap]
    · have bound : |Z i-x|≤H+h*M+δ+travel := by
        apply abs_le.mpr; constructor <;> linarith only [inside.1,inside.2,cp,rH,hm,dp,bp]
      exact far.not_ge bound
  · rcases Set.mem_singleton_iff.mp e with rfl
    dsimp only [Prod.fst,Prod.snd]
    refine ⟨low,by linarith only [high,cp,rH],?_⟩
    intro i hi inside
    rcases isolate i hi with co|far
    · linarith only [co,inside.2,gap]
    · have bound : |Z i-x|≤H+h*M+δ+travel := by
        apply abs_le.mpr; constructor <;> linarith only [inside.1,inside.2,cp,rH,hm,dp,bp]
      exact far.not_ge bound

end KS.Stability

