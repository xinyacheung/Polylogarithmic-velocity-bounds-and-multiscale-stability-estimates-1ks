import KS.Stability.Clamped.ReverseAncestorAffineCollar

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem reverse_ancestor_weight_on_actual_wall {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) {T : ℝ≥0}
    (s left width v e : ℝ) (l d : C(TimeInterval T,ℝ))
    (hl : ∀ t,l t=left+v*t.val) (hd : ∀ t,d t=width+e*t.val)
    (r : ℝ) (hr : r∈Icc 0 T.val) (y : ℝ) :
    actualAncestorReverseWeight j s T.val left width v e (r,y)=
      Real.exp (2*∑ i,(j i).observe 0 0
        (l (timeReverse T (projIcc 0 T.val T.property r))+
          d (timeReverse T (projIcc 0 T.val T.property r))*y)
        (s+(timeReverse T (projIcc 0 T.val T.property r)).val)) := by
  have hc : (timeReverse T (projIcc 0 T.val T.property r)).val=T.val-r := by
    change T.val-(projIcc 0 T.val T.property r).val=T.val-r
    rw [congrArg Subtype.val (projIcc_of_mem T.property hr)]
  rw [hl,hd,hc]
  unfold actualAncestorReverseWeight actualAncestorReversePotential ancestorReverseChart
  rw [show s+T.val-r=s+(T.val-r) by ring]

/-- Actual reverse clamped energy with the SAME finite ancestor weight
at both endpoints. No approximation or extension weight replaces it.
Only actual positive-width walls and the protected coefficient collar enter. -/
theorem actual_reverse_ancestor_time_energy
    {n : ℕ} {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
    (W : ReverseClampedEvolution φ hφ s l d v e M f) (hs : 0<s) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs))
    (hbc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y=(v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      c t y=e/(2*d (timeReverse T t)))
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (left width : ℝ)
    (hl : ∀ t,l t=left+v*t.val) (hwidth : ∀ t,d t=width+e*t.val)
    (a₀ b₀ c₀ d₀ : ℝ) (ha₀ : 0<a₀) (hab₀ : a₀≤b₀)
    (htI : ∀ i t,t∈Icc a₀ b₀ → t∈Icc (j i).a (j i).b)
    (hBuf : ∀ i t,t∈Icc a₀ b₀ → ∀ x∈Icc c₀ d₀,
      x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ))
          ((j i).v-4*(j i).age*((j i).L:ℝ)))
    (a h : ℝ) (ha : 0≤a) (hah : a≤h) (ht : h<T.val)
    (A B δ : ℝ) (hAa : A<a) (hhB : h<B) (hδ : 0<δ)
    (hMap : MapsTo (ancestorReverseChart s T.val left width v e)
      (Icc A B ×ˢ Icc (-δ) (1+δ)) (Ioo a₀ b₀ ×ˢ Ioo c₀ d₀)) :
    let q := actualAncestorReverseWeight j s T.val left width v e
    let F := globalOperatorForce (explicitCurvatureTimeGenerator (d.comp (timeReverse T))
      (fun t => hd (timeReverse T t)) b c) W.ageCurvature
    let P := fun r => W.agePath (projIcc 0 T.val T.property r)
    (∀ r∈Icc 0 T.val,∀ y,q (r,y)=Real.exp (2*∑ i,(j i).observe 0 0
      (l (timeReverse T (projIcc 0 T.val T.property r))+
        d (timeReverse T (projIcc 0 T.val T.property r))*y)
      (s+(timeReverse T (projIcc 0 T.val T.property r)).val))) ∧
    roughCellPair (fun y => q (h,y)) (P h) (P h)-
      roughCellPair (fun y => q (a,y)) (P a) (P a)=
      2*(∫ r in a..h,roughCellPair (fun y => q (r,y)) (F r) (W.ageCurvature r))+
      4*(∫ r in a..h,roughCellPair (fun y => planeY q (r,y)) (F r) (cellVolterra (W.ageCurvature r)))+
      2*(∫ r in a..h,roughCellPair (fun y => planeY (planeY q) (r,y)) (F r) (P r))+
        (∫ r in a..h,roughCellPair (fun y => planeT q (r,y)) (P r) (P r)) := by
  dsimp only
  refine ⟨fun r hr y => reverse_ancestor_weight_on_actual_wall j s left width v e l d hl hwidth r hr y,?_⟩
  obtain ⟨N,⟨J⟩⟩ := actual_reverse_ancestor_collar_approximation j s T.val left width v e
    a₀ b₀ c₀ d₀ ha₀ hab₀ htI hBuf hAa hah hhB hδ hMap
  exact reverse_actual_rough_test_limit W hs hd b c hbc a h ha hah ht J.j J.w J.continuous J.time J.space
    (fun i r y => ![actualAncestorReverseWeight j s T.val left width v e,
      planeY (actualAncestorReverseWeight j s T.val left width v e),
      planeY (planeY (actualAncestorReverseWeight j s T.val left width v e))] i (r,y))
    (fun r y => planeT (actualAncestorReverseWeight j s T.val left width v e) (r,y))
    N J.bound J.timeBound J.limit J.timeLimit J.ends

end KS.Stability
