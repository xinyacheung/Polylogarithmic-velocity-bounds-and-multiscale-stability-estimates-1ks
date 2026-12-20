import KS.Stability.Reverse.FourSlotIntegrable
import KS.Stability.JointWalls.TiltedAncestorEnergy
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem joint_wall_tilted_physical_time_energy
    {n : ℕ} {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
    (W : ReverseClampedEvolution φ hφ s l d v e M f) (hs : 0<s) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs))
    (hbc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y=(v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      c t y=e/(2*d (timeReverse T t)))
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (left width o u β : ℝ)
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
    let q := fun z => Real.exp (2*jointAncestorDaviesPotential j s T.val left width v e o u β z)
    let F := globalOperatorForce (explicitCurvatureTimeGenerator (d.comp (timeReverse T))
      (fun t => hd (timeReverse T t)) b c) W.ageCurvature
    let P := fun r => W.agePath (projIcc 0 T.val T.property r)
    let R₀ := fun r => roughCellPair (fun y => q (r,y)) (F r) (W.ageCurvature r)
    let R₁ := fun r => roughCellPair (fun y => planeY q (r,y)) (F r) (cellVolterra (W.ageCurvature r))
    let R₂ := fun r => roughCellPair (fun y => planeY (planeY q) (r,y)) (F r) (P r)
    let Rₜ := fun r => roughCellPair (fun y => planeT q (r,y)) (P r) (P r)
    let S := fun r => 2*R₀ r+4*R₁ r+2*R₂ r+Rₜ r
    let τ := fun t : ℝ => s+T.val-t
    IntervalIntegrable S volume a h ∧
      roughCellPair (fun y => q (h,y)) (P h) (P h)-
        roughCellPair (fun y => q (a,y)) (P a) (P a)=∫ t in τ h..τ a,S (τ t) := by
  intro q F P R₀ R₁ R₂ Rₜ S τ
  have E := joint_wall_tilted_ancestor_energy W hs hd b c hbc j left width o u β hl hwidth
    a₀ b₀ c₀ d₀ ha₀ hab₀ htI hBuf a h ha hah ht A B δ hAa hhB hδ hMap
  obtain ⟨N,⟨J⟩⟩ := joint_wall_tilted_ancestor_test j s T.val left width v e o u β
    a₀ b₀ c₀ d₀ ha₀ hab₀ htI hBuf hAa hah hhB hδ hMap
  obtain ⟨I₀,I₁,I₂,Iₜ⟩ := reverse_four_slot_integrable W hs hd b c hbc a h ha hah ht J.j J.w J.continuous J.time J.space
    (fun i r y => ![(fun z => Real.exp (2*jointAncestorDaviesPotential j s T.val left width v e o u β z)),
      planeY ((fun z => Real.exp (2*jointAncestorDaviesPotential j s T.val left width v e o u β z))),
      planeY (planeY ((fun z => Real.exp (2*jointAncestorDaviesPotential j s T.val left width v e o u β z))))] i (r,y))
    (fun r y => planeT ((fun z => Real.exp (2*jointAncestorDaviesPotential j s T.val left width v e o u β z))) (r,y))
    N J.bound J.timeBound J.limit J.timeLimit J.ends

  change IntervalIntegrable R₀ volume a h at I₀
  change IntervalIntegrable R₁ volume a h at I₁
  change IntervalIntegrable R₂ volume a h at I₂
  change IntervalIntegrable Rₜ volume a h at Iₜ
  have Q₀ := I₀.const_mul 2
  have Q₁ := I₁.const_mul 4
  have Q₂ := I₂.const_mul 2
  refine ⟨(((Q₀.add Q₁).add Q₂).add Iₜ),?_⟩
  have flip := intervalIntegral.integral_comp_sub_left (a := τ h) (b := τ a) S (s+T.val)
  have f (r : ℝ) : s+T.val-τ r=r := by dsimp only [τ]; ring
  simp only [f] at flip
  rw [flip]
  dsimp only [S]
  rw [intervalIntegral.integral_add ((Q₀.add Q₁).add Q₂) Iₜ,
    intervalIntegral.integral_add (Q₀.add Q₁) Q₂,intervalIntegral.integral_add Q₀ Q₁]
  simp only [intervalIntegral.integral_const_mul]
  exact E

end KS.Stability
