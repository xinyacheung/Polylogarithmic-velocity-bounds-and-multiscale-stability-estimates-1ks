import KS.Stability.Reverse.JointFlankTest
import KS.Stability.Clamped.ReverseActualAncestorTimeEnergy
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Actual reverse equation tested with both the ancestor and the reciprocal flank
weight at both true endpoints, on the same reflected time slice. -/
theorem reverse_joint_flank_time_energy
    {n : ℕ} {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
    (W : ReverseClampedEvolution φ hφ s l d v e M f) (hs : 0<s) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs))
    (hbc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y=(v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      c t y=e/(2*d (timeReverse T t)))
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (left width : ℝ)
    (R : ℝ) (hR : 0<R) {K : ℝ} (hK : 0<K) {r₀ r₁ : ℝ}
    (h₀ : 0≤r₀) (h₁ : r₀<r₁) (hP : 0<1-3*r₁^4/20)
    (_hl : ∀ t,l t=left+v*t.val) (_hwidth : ∀ t,d t=width+e*t.val)
    (a₀ b₀ c₀ d₀ : ℝ) (ha₀ : 0<a₀) (hab₀ : a₀≤b₀) (hcd : c₀≤d₀)
    (htI : ∀ i t,t∈Icc a₀ b₀ → t∈Icc (j i).a (j i).b)
    (hBuf : ∀ i t,t∈Icc a₀ b₀ → ∀ x∈Icc c₀ d₀,
      x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ))
          ((j i).v-4*(j i).age*((j i).L:ℝ)))
    (a h : ℝ) (ha : 0≤a) (hah : a≤h) (ht : h<T.val)
    (A B δ : ℝ) (hAa : A<a) (hhB : h<B) (hδ : 0<δ)
    (hMap : MapsTo (ancestorReverseChart s T.val left width v e)
      (Icc A B ×ˢ Icc (-δ) (1+δ)) (Ioo a₀ b₀ ×ˢ Ioo c₀ d₀)) :
    let q := fun z => actualAncestorReverseWeight j s T.val left width v e z / physicalTwoFlankWeight φ hφ R hR K r₀ r₁ (ancestorReverseChart s T.val left width v e z).1 (ancestorReverseChart s T.val left width v e z).2
    let F := globalOperatorForce (explicitCurvatureTimeGenerator (d.comp (timeReverse T))
      (fun t => hd (timeReverse T t)) b c) W.ageCurvature
    let P := fun r => W.agePath (projIcc 0 T.val T.property r)
    roughCellPair (fun y => q (h,y)) (P h) (P h)-
      roughCellPair (fun y => q (a,y)) (P a) (P a)=
      2*(∫ r in a..h,roughCellPair (fun y => q (r,y)) (F r) (W.ageCurvature r))+
      4*(∫ r in a..h,roughCellPair (fun y => planeY q (r,y)) (F r) (cellVolterra (W.ageCurvature r)))+
      2*(∫ r in a..h,roughCellPair (fun y => planeY (planeY q) (r,y)) (F r) (P r))+
        (∫ r in a..h,roughCellPair (fun y => planeT q (r,y)) (P r) (P r)) := by
  dsimp only
  obtain ⟨N,⟨J⟩⟩ := reverse_joint_flank_test j R hR hK h₀ h₁ hP s T.val left width v e
    a₀ b₀ c₀ d₀ ha₀ hab₀ hcd htI hBuf hAa hah hhB hδ hMap
  exact reverse_actual_rough_test_limit W hs hd b c hbc a h ha hah ht J.j J.w J.continuous J.time J.space
    (fun i r y => ![(fun z => actualAncestorReverseWeight j s T.val left width v e z / physicalTwoFlankWeight φ hφ R hR K r₀ r₁ (ancestorReverseChart s T.val left width v e z).1 (ancestorReverseChart s T.val left width v e z).2),
      planeY (fun z => actualAncestorReverseWeight j s T.val left width v e z / physicalTwoFlankWeight φ hφ R hR K r₀ r₁ (ancestorReverseChart s T.val left width v e z).1 (ancestorReverseChart s T.val left width v e z).2),
      planeY (planeY (fun z => actualAncestorReverseWeight j s T.val left width v e z / physicalTwoFlankWeight φ hφ R hR K r₀ r₁ (ancestorReverseChart s T.val left width v e z).1 (ancestorReverseChart s T.val left width v e z).2))] i (r,y))
    (fun r y => planeT (fun z => actualAncestorReverseWeight j s T.val left width v e z / physicalTwoFlankWeight φ hφ R hR K r₀ r₁ (ancestorReverseChart s T.val left width v e z).1 (ancestorReverseChart s T.val left width v e z).2) (r,y))
    N J.bound J.timeBound J.limit J.timeLimit J.ends

end KS.Stability
