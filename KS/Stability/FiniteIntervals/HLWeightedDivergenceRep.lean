import KS.Stability.FiniteIntervals.HLActualEntropyDivergence
import KS.Stability.FiniteIntervals.HLCapWeightRegularity
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
theorem finite_HL_weighted_divergence_representative (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p epoch x₀ r L temp a b l h m V : ℝ} (hL : 0<L) (ab : a≤b) (lh : l≤h)
    (htime : ∀ s∈Icc a b,0<epoch+r^4*(L*s))
    (W : ℝ → ℝ → ℝ) :
    let S := Icc a b ×ˢ Icc l h
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let J := fun t => finiteProtectedHLEntropyStress (U t) ((L^3)⁻¹) (r^2/L) m
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))
    let FT := fun t z => deriv (fun s => W s z*((U s z-m)^2/2)) t
    let FX := fun t z => deriv (fun y => W t y*(finiteProtectedHLEntropyFlux (U t y) m-J t y)) z
    let DT := fun t z => deriv (fun s => W s z) t
    let DX := fun t z => deriv (W t) z
    let D := fun z : ℝ × ℝ => temp*(FT z.1 z.2+FX z.1 z.2)-(temp*V/2)*(DT z.1 z.2+m*DX z.1 z.2)
    ContinuousOn (Function.uncurry W) S → ContinuousOn (Function.uncurry DT) S → ContinuousOn (Function.uncurry DX) S →
    (∀ z∈S,DifferentiableAt ℝ (fun s => W s z.2) z.1 ∧ DifferentiableAt ℝ (W z.1) z.2) →
    (∀ z∈Icc l h,W a z=0 ∧ W b z=0) → (∀ t∈Icc a b,W t l=0 ∧ W t h=0) →
    ContinuousOn D S ∧ (∫ z,D z ∂μ)=0 := by
  intro S U J μ FT FX DT DX D cw ct cx localJets bt bx
  have H (k) (hk : k≤4) := finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀) (l:=l) (h:=h) htime k hk
  have cU := H 0 (by decide)
  have c₁ := H 1 (by decide)
  simp only [iteratedDeriv_zero] at cU
  simp only [iteratedDeriv_one] at c₁
  let v := fun z : ℝ × ℝ => U z.1 z.2-m
  have cv : ContinuousOn v S := cU.sub continuousOn_const
  have cJ : ContinuousOn (fun z : ℝ × ℝ => J z.1 z.2) S :=
    ((continuousOn_const.mul (cv.mul (H 3 (by decide)))).add (continuousOn_const.mul (c₁.mul (H 2 (by decide))))).sub (continuousOn_const.mul (cv.mul c₁))
  have cQ : ContinuousOn (fun z : ℝ × ℝ => finiteProtectedHLEntropyFlux (U z.1 z.2) m) S :=
    (continuousOn_const.mul ((cv.pow 2).div_const 2)).add ((cv.pow 3).div_const 3)
  constructor
  · have Cs := ((cw.mul ((continuousOn_const (c:= -(L^3)⁻¹)).mul ((H 2 (by decide)).pow 2) |>.add
      ((continuousOn_const (c:=r^2/L)).mul (c₁.pow 2)))).add (ct.mul ((cv.pow 2).div_const 2))).add (cx.mul (cQ.sub cJ))
    apply ((continuousOn_const (c:=temp)).mul Cs |>.sub ((continuousOn_const (c:=temp*V/2)).mul (ct.add ((continuousOn_const (c:=m)).mul cx)))).congr
    intro z hz
    obtain ⟨T,X⟩ := localJets z hz
    have d := physicalKS_finiteProtectedHL_weighted_slow_entropy_source φ hφ (p:=p) (x₀:=x₀) hL (htime z.1 hz.1) z.2 m W T.hasDerivAt X.hasDerivAt
    dsimp only [D,FT,FX,J,DT,DX,U]
    rw [d]; rfl
  · apply finite_HL_actual_entropy_divergence φ hφ hL ab lh htime W DT DX _ _ bt bx
    · intro g hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl|rfl
      exacts [cw,ct,cx]
    · intro s hs z hz
      have P := localJets (s,z) ⟨hs,hz⟩
      exact ⟨P.1.hasDerivAt,P.2.hasDerivAt⟩
end KS.Stability


