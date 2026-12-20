import KS.Stability.Clamped.ForwardAncestorTimeEnergy
import KS.Stability.Clamped.ForwardFourSlotIntegrable
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- A single integrable density for the actual four weak-test slots.
The first three are the spatial generator, and the last is the time
derivative of exactly the same weight. -/
theorem actual_forward_ancestor_integrated_energy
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
    let H : ℝ → ℝ := fun r =>
      2*roughCellPair (fun y => q (r,y)) (F r) (W.curvature r)+
      4*roughCellPair (fun y => planeY q (r,y)) (F r) (cellVolterra (W.curvature r))+
      2*roughCellPair (fun y => planeY (planeY q) (r,y)) (F r) (P r)+
      roughCellPair (fun y => planeT q (r,y)) (P r) (P r)
    IntervalIntegrable H volume a h ∧
    roughCellPair (fun y => q (h,y)) (P h) (P h)-
      roughCellPair (fun y => q (a,y)) (P a) (P a)=(∫ r in a..h,H r) := by
  intro q F P H
  obtain ⟨N,⟨J⟩⟩ := actual_forward_ancestor_collar_approximation j s left width v e
    a₀ b₀ c₀ d₀ ha₀ hab₀ htI hBuf hAa hah hhB hδ hMap
  obtain ⟨i₀,i₁,i₂,i₃⟩ := actual_forward_four_slot_integrable W hs hd b c hbc a h ha hah ht J.j J.w J.continuous J.time J.space
    (fun i r y => ![q,planeY q,planeY (planeY q)] i (r,y))
    (fun r y => planeT q (r,y)) N J.bound J.timeBound J.limit J.timeLimit J.ends
  change IntervalIntegrable (fun r => roughCellPair (fun y => q (r,y)) (F r) (W.curvature r)) volume a h at i₀
  change IntervalIntegrable (fun r => roughCellPair (fun y => planeY q (r,y)) (F r)
    (cellVolterra (W.curvature r))) volume a h at i₁
  change IntervalIntegrable (fun r => roughCellPair (fun y => planeY (planeY q) (r,y)) (F r) (P r)) volume a h at i₂
  change IntervalIntegrable (fun r => roughCellPair (fun y => planeT q (r,y)) (P r) (P r)) volume a h at i₃
  have I := (((i₀.const_mul 2).add (i₁.const_mul 4)).add (i₂.const_mul 2))
  refine ⟨I.add i₃,?_⟩
  have E := (actual_forward_ancestor_time_energy W hs hd b c hbc j left width hl hwidth
    a₀ b₀ c₀ d₀ ha₀ hab₀ htI hBuf a h ha hah ht A B δ hAa hhB hδ hMap).2
  unfold H
  rw [intervalIntegral.integral_add I i₃,intervalIntegral.integral_add ((i₀.const_mul 2).add (i₁.const_mul 4)) (i₂.const_mul 2),
    intervalIntegral.integral_add (i₀.const_mul 2) (i₁.const_mul 4)]
  simpa only [intervalIntegral.integral_const_mul] using E

end KS.Stability
