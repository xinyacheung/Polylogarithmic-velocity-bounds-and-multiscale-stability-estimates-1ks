import KS.Stability.Clamped.ForwardAncestorAffineCollar
import KS.Stability.PhysicalSpace.ActualRoughTestLimit

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators

namespace KS.Stability

/-- Weak time energy of the actual forward clamp, with the original
ancestor negative exponential at both endpoints. The four physical
coefficients are approached by the same rough-test approximation. -/
theorem actual_forward_ancestor_time_energy
    {n : ℕ} {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
    (W : ClampedEvolution φ hφ s l d v e M f) (hs : 0<s) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs))
    (hbc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y= -(v+e*y.val-physicalKSHeightSlope φ hφ (s+t.val) (l t+d t*y.val))/d t ∧
      c t y=deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y.val)-e/(2*d t))
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (left width : ℝ)
    (hl : ∀ t,l t=left+v*t.val) (hwidth : ∀ t,d t=width+e*t.val)
    (a₀ b₀ c₀ d₀ : ℝ) (ha₀ : 0<a₀) (hab₀ : a₀≤b₀)
    (htI : ∀ i t,t∈Icc a₀ b₀ → t∈Icc (j i).a (j i).b)
    (hBuf : ∀ i t,t∈Icc a₀ b₀ → ∀ x∈Icc c₀ d₀,
      x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)))
    (a h : ℝ) (ha : 0≤a) (hah : a≤h) (ht : h<T.val)
    (A B δ : ℝ) (hAa : A<a) (hhB : h<B) (hδ : 0<δ)
    (hMap : MapsTo (ancestorForwardChart s left width v e)
      (Icc A B ×ˢ Icc (-δ) (1+δ)) (Ioo a₀ b₀ ×ˢ Ioo c₀ d₀)) :
    let q := actualAncestorForwardWeight j s left width v e
    let F := globalOperatorForce (explicitCurvatureTimeGenerator d hd b c) W.curvature
    let P := fun r => W.path (projIcc 0 T.val T.property r)
    (∀ τ ∈ Icc 0 T.val,∀ y,
      let r := projIcc 0 T.val T.property τ
      q (τ,y)=Real.exp (-(2*∑ i,(j i).observe 0 0 (l r+d r*y) (s+r.val)))) ∧
    roughCellPair (fun y => q (h,y)) (P h) (P h)-
      roughCellPair (fun y => q (a,y)) (P a) (P a)=
      2*(∫ r in a..h,roughCellPair (fun y => q (r,y)) (F r) (W.curvature r))+
      4*(∫ r in a..h,roughCellPair (fun y => planeY q (r,y)) (F r)
        (cellVolterra (W.curvature r)))+
      2*(∫ r in a..h,roughCellPair (fun y => planeY (planeY q) (r,y)) (F r) (P r))+
      (∫ r in a..h,roughCellPair (fun y => planeT q (r,y)) (P r) (P r)) := by
  intro q F P
  refine ⟨?_,?_⟩
  · intro τ hτ y r
    have H : (r : ℝ)=τ := congrArg Subtype.val (projIcc_of_mem T.property hτ)
    let r₀ : TimeInterval T := r
    have e₁ : l r₀ = left+v*τ := (hl r₀).trans (congrArg (fun z => left+v*z) H)
    have e₂ : d r₀ = width+e*τ := (hwidth r₀).trans (congrArg (fun z => width+e*z) H)
    change q (τ,y)=Real.exp (-(2*∑ i,(j i).observe 0 0 (l r₀+d r₀*y) (s+r₀.val)))
    rw [e₁,e₂,show r₀.val=τ from H]
    change Real.exp (2*(-(∑ i,(j i).observe 0 0
      (left+v*τ+(width+e*τ)*y) (s+τ)))) = _
    congr 1
    ring
  obtain ⟨N,⟨J⟩⟩ := actual_forward_ancestor_collar_approximation j s left width v e
    a₀ b₀ c₀ d₀ ha₀ hab₀ htI hBuf hAa hah hhB hδ hMap
  exact actual_rough_test_limit W hs hd b c hbc a h ha hah ht J.j J.w J.continuous J.time J.space
    (fun i r y => ![q,planeY q,planeY (planeY q)] i (r,y))
    (fun r y => planeT q (r,y)) N J.bound J.timeBound J.limit J.timeLimit J.ends


end KS.Stability
