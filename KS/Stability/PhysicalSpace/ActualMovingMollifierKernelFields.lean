import KS.Stability.PhysicalSpace.ActualMovingRegularizedJetFields
import KS.Stability.PhysicalSpace.LinearizedHeightCommutatorWindow
import KS.Stability.PhysicalSpace.ActualNormalizedCutoffFourier

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators Topology

namespace KS.Stability

set_option maxHeartbeats 360000 in
/-- The actual moving mollifier generator on the receiving box.
The commutator is supplied by the already verified real normalized
kernel and uses the same positive elapsed trajectory. -/
theorem IsPhysicalLinearizedHeight.actual_moving_mollifier_kernel_fields
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0) (hs : 0 < s)
    (P₀ : H1) (P : C(TimeInterval T,H1)) (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P)
    (ε : ℝ) (hε : 0 < ε) (χ : ℝ → ℝ) (hχ : Continuous χ)
    (p s₀ a b c d : ℝ) (hab : a ≤ b) (ha : (s : ℝ) < a) (hb : b ≤ (s : ℝ)+T) :
    let ρ := physicalLinearizedHeightMollifier ε hε
    let S := Icc a b ×ˢ Icc c d
    let x := fun z : ℝ × ℝ => z.2+p*(z.1-s₀)
    let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
    let J := fun z : ℝ × ℝ => χ z.2*((linearizedHeightWeakRHS φ hφ s T P
        (centeredLinearizedHeightKernel ρ (x z)) (z.1-s)).re+p*deriv (V z.1) (x z))
    ContinuousOn (fun z : ℝ × ℝ => V z.1 (x z)) S ∧ ContinuousOn J S := by
  let ρ := physicalLinearizedHeightMollifier ε hε
  let S := Icc a b ×ˢ Icc c d
  let x := fun z : ℝ × ℝ => z.2+p*(z.1-s₀)
  let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
  let τ := fun t => Set.projIcc 0 (T : ℝ) T.property (t-(s : ℝ))
  let a₀ : TimeInterval T := ⟨a-(s : ℝ),by linarith only [ha],by linarith only [hab,hb]⟩
  let b₀ : TimeInterval T := ⟨b-(s : ℝ),by linarith only [ha,hab],by linarith only [hb]⟩
  have ha₀ : 0 < (a₀ : ℝ) := sub_pos.mpr ha
  have hab₀ : (a₀ : ℝ) ≤ b₀ := sub_le_sub_right hab _
  have hA : (s : ℝ)+(a₀ : ℝ)=a := by dsimp [a₀]; ring
  have hB : (s : ℝ)+(b₀ : ℝ)=b := by dsimp [b₀]; ring
  obtain ⟨hc,hi,hn,hm,he⟩ := physicalLinearizedHeightMollifier_spec ε hε
  obtain ⟨_,_,hComm⟩ := hP.centered_kernel_commutator_window φ hφ s T P₀ P a₀ b₀ ha₀ hab₀
  obtain ⟨C,hC,hCe,_,_⟩ := hComm ρ ε hc hn hm he
  let f := fun z : ℝ × ℝ => (z.1,x z)
  have hf : Continuous f := continuous_fst.prodMk
    (continuous_snd.add (continuous_const.mul (continuous_fst.sub continuous_const)))
  let U := (fun z : ℝ × ℝ => physicalKSHeightSlope φ hφ z.1 z.2) ∘ f
  have hU : ContinuousOn U S := by
    have H := physicalKS_slope_joint_jet φ hφ 0 (by decide)
    simp only [iteratedDeriv_zero] at H
    have hf' : MapsTo f S (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) :=
      fun z hz => ⟨((show 0 ≤ (s : ℝ) from s.property).trans_lt ha).trans_le hz.1.1,mem_univ _⟩
    exact H.comp hf.continuousOn hf'
  let J := fun k (z : ℝ × ℝ) => iteratedDeriv k (V z.1) (x z)
  have hJ (k : ℕ) : ContinuousOn (J k) S :=
    hP.actual_moving_jet_box_continuous φ hφ s T P₀ P ρ hc p s₀ a b c d ha.le hb k
  let M := fun z : ℝ × ℝ => χ z.2*(-J 4 z-J 2 z-(U z-p)*J 1 z+C (f z))
  have hM : ContinuousOn M S :=
    (hχ.comp continuous_snd).continuousOn.mul
      ((((hJ 4).neg.sub (hJ 2)).sub ((hU.sub continuousOn_const).mul (hJ 1))).add
        ((hC.comp hf).continuousOn))
  refine ⟨?_,?_⟩
  · have H := hJ 0
    simpa only [J,iteratedDeriv_zero] using H
  · apply hM.congr
    intro z hz
    have hzT : z.1-(s : ℝ) ∈ Icc 0 (T : ℝ) :=
      ⟨sub_nonneg.mpr (ha.le.trans hz.1.1),by linarith only [hb,hz.1.2]⟩
    have hv : (τ z.1 : ℝ)=z.1-(s : ℝ) :=
      congrArg Subtype.val (Set.projIcc_of_mem (a := (0 : ℝ)) (b := (T : ℝ)) T.property hzT)
    have hτ : (s : ℝ)+(τ z.1 : ℝ)=z.1 := by rw [hv]; ring
    have hCz : C (f z)= centeredLinearizedHeightDriftError ρ (physicalKSHeightSlope φ hφ z.1)
        (fun y => ((h1D1 (P (τ z.1))) y).re) (x z) :=
      hCe z.1 (by simpa only [hA,hB] using hz.1) (x z)
    have H := hP.regularized_RHS_with_drift_error φ hφ s T hs P₀ P ρ hc hi (τ z.1) (x z)
    dsimp only at H
    rw [hτ,hv,←hCz] at H
    change χ z.2*((linearizedHeightWeakRHS φ hφ s T P
      (centeredLinearizedHeightKernel ρ (x z)) (z.1-s)).re+p*deriv (V z.1) (x z)) = M z
    rw [H]
    dsimp only [M,J,U,Function.comp_apply,f]
    rw [iteratedDeriv_one]
    ring


end KS.Stability
