import KS.Stability.Reverse.JointLocalFreeFeetTransfer
open Set
namespace KS.Stability

/-- All grid labels strictly between two explicitly selected birth rays
arrive near the true central receiver. The physical common-base interval
has width proportional to elapsed time times the current true foot jump. -/
theorem reverse_joint_local_grid_cluster (H G : ℝ→ℝ) (Z : ℤ→ℝ)
    {a b h T x δ E o s L R B l f : ℝ} (ab : a≤b) (hp : 0<h)
    (Tp : 0<T) (dp : 0<δ) (hc : ContinuousOn H (Icc a b)) (gc : ContinuousOn G (Icc a b))
    (hl : l∈Icc a b) (hf : f∈Icc a b)
    (lm : ∀ q∈Icc a b,shallowForesightAction H h x l≤shallowForesightAction H h x q)
    (fm : ∀ q∈Icc a b,shallowForesightAction H h x f≤shallowForesightAction H h x q)
    (close : ∀ z∈Icc (x-δ) (x+δ),
      |finiteProtectedHLValue H a b h z-finiteProtectedHLValue G a b (h+T) z|≤E)
    (rays : ∀ X∈Icc (x-δ) (x+δ),∀ q∈Icc a b,
      (∀ y∈Icc a b,shallowForesightAction G (h+T) X q≤shallowForesightAction G (h+T) X y) →
      let A := X-T*((X-q)/(h+T))
      A∈Icc L R ∧ ∀ j : ℤ,o+j*s∈Icc L R →
        (A<o+j*s → X-B≤Z j) ∧ (o+j*s<A → Z j≤X+B)) :
    let e := 2*E/δ+δ/(2*h)+δ/(2*(h+T))
    ∃ α∈Icc L R,∃ β∈Icc L R, 2*δ+T*((x-l)/h-(x-f)/h-2*e)≤β-α ∧
      ∀ j : ℤ,o+j*s∈Ioo α β → |Z j-x|≤δ+B := by
  intro e
  obtain ⟨l₀,lI,f₀,fI,lmin,fmin,lv,fv,_⟩ :=
    reverse_joint_local_free_feet_transfer H G ab hp (add_pos hp Tp) dp le_rfl hc gc hl hf lm fm close
  let α := x-δ-T*((x-δ-l₀)/(h+T))
  let β := x+δ-T*((x+δ-f₀)/(h+T))
  have A := rays (x-δ) ⟨le_rfl,by linarith only [dp]⟩ l₀ lI lmin
  have B' := rays (x+δ) ⟨by linarith only [dp],le_rfl⟩ f₀ fI fmin
  refine ⟨α,A.1,β,B'.1,?_,?_⟩
  · dsimp only [α,β,e]
    nlinarith only [mul_le_mul_of_nonneg_left lv Tp.le,mul_le_mul_of_nonneg_left fv Tp.le]
  · intro j hj
    have ij : o+j*s∈Icc L R := ⟨A.1.1.trans hj.1.le,hj.2.le.trans B'.1.2⟩
    exact abs_le.mpr ⟨by linarith only [(A.2 j ij).1 hj.1],by linarith only [(B'.2 j ij).2 hj.2]⟩

end KS.Stability
