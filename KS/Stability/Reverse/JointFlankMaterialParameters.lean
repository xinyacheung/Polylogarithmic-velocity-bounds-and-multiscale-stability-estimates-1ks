import KS.Stability.Reverse.JointFlankMaterialDrift

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology

namespace KS.Stability

/-- The parameter part of the continuous weight's material derivative
is bounded on the same pair of true sampling flanks. The local drift
and the value of the normalized observation remain explicit. -/
theorem reverse_joint_flank_material_parameters (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : 0 < r)
    {K : ℝ} (hK : 0 < K) {t : ℝ} (ht : 0 < t) (x M c v : ℝ) (mp : 0≤M)
    (hL : ∀ y, r⁻¹*(x-y) ∈ Icc (1 : ℝ) 2 → |physicalKSHeightSlope φ hφ t y-c| ≤ M)
    (hR : ∀ y, (-r)⁻¹*(x-y) ∈ Icc (1 : ℝ) 2 → |physicalKSHeightSlope φ hφ t y-c| ≤ M) :
    let m := physicalTwoFlankCenter φ hφ r hr
    let a := physicalTwoFlankAmplitude φ hφ r hr K
    let b := physicalTwoFlankHalfJump φ hφ r hr t x/K
    let C := fun j => ∫ y, |(schwartzDerivative j unitFlankKernel y).re|
    let S := M*(|r|⁻¹)^4*C 4+M*(|r|⁻¹)^2*C 2+M^2*|r|⁻¹*C 1/2
    |(deriv (fun τ => m τ x) t+c*deriv (m t) x) +
      v*(deriv (fun τ => a τ x) t+c*deriv (a t) x)| / a t x ≤
      (1+|v| *|deriv flankAmplitudeFloor b|)*S/K := by
  dsimp only
  let L := fun τ y => physicalKSFlankSample φ hφ
    (centeredLinearizedHeightKernel (physicalFlankKernel r hr.ne') y) τ
  let R := fun τ y => physicalKSFlankSample φ hφ
    (centeredLinearizedHeightKernel (physicalFlankKernel (-r) (neg_ne_zero.mpr hr.ne')) y) τ
  let m := physicalTwoFlankCenter φ hφ r hr
  let a := physicalTwoFlankAmplitude φ hφ r hr K
  let b := fun τ y => physicalTwoFlankHalfJump φ hφ r hr τ y/K
  let C := fun j => ∫ y, |(schwartzDerivative j unitFlankKernel y).re|
  let T := M*(|r|⁻¹)^4*C 4+M*(|r|⁻¹)^2*C 2+M^2*|r|⁻¹*C 1/2
  let DL := deriv (fun τ => L τ x) t+c*deriv (L t) x
  let DR := deriv (fun τ => R τ x) t+c*deriv (R t) x
  have hDL : |DL|≤T := reverse_joint_flank_material_drift φ hφ r hr.ne' ht x M c mp hL
  have hDR : |DR|≤T := by simpa only [DR,T,C,R,abs_neg] using (reverse_joint_flank_material_drift φ hφ (-r) (neg_ne_zero.mpr hr.ne') ht x M c mp hR)
  have hLt : DifferentiableAt ℝ (fun τ => L τ x) t :=
    (physicalKSFlankSample_centered_time_deriv φ hφ _ x ht).differentiableAt
  have hRt : DifferentiableAt ℝ (fun τ => R τ x) t :=
    (physicalKSFlankSample_centered_time_deriv φ hφ _ x ht).differentiableAt
  have hLx : DifferentiableAt ℝ (L t) x :=
    ((physicalKSFlankSample_spatial_jets φ hφ _ (physicalFlankKernel_spec r hr.ne').1 ht 0).1.differentiable (by simp)) x
  have hRx : DifferentiableAt ℝ (R t) x :=
    ((physicalKSFlankSample_spatial_jets φ hφ _ (physicalFlankKernel_spec (-r) (neg_ne_zero.mpr hr.ne')).1 ht 0).1.differentiable (by simp)) x
  have hf : DifferentiableAt ℝ flankAmplitudeFloor (b t x) :=
    flankAmplitudeFloor_contDiff.differentiable (by simp) _
  have halfSum (i j : ℝ) : m i j = (L i j+R i j)/2 := rfl
  have halfDiff (i j : ℝ) : b i j = ((L i j-R i j)/2)/K := rfl
  have ha (i j : ℝ) : a i j = K*flankAmplitudeFloor (b i j) := rfl
  have hmD : deriv (fun τ => m τ x) t+c*deriv (m t) x = (DL+DR)/2 := by
    rw [funext (fun τ => halfSum τ x),funext (halfSum t),
      ((hLt.hasDerivAt.fun_add hRt.hasDerivAt).div_const 2).deriv,
      ((hLx.hasDerivAt.fun_add hRx.hasDerivAt).div_const 2).deriv]
    dsimp [DL,DR]
    ring
  have haD : deriv (fun τ => a τ x) t+c*deriv (a t) x =
      deriv flankAmplitudeFloor (b t x)*((DL-DR)/2) := by
    have Ht : HasDerivAt (fun τ => b τ x)
      (((deriv (fun τ => L τ x) t-deriv (fun τ => R τ x) t)/2)/K) t :=
      ((hLt.hasDerivAt.fun_sub hRt.hasDerivAt).div_const 2).div_const K
    have Hx : HasDerivAt (b t) (((deriv (L t) x-deriv (R t) x)/2)/K) x :=
      ((hLx.hasDerivAt.fun_sub hRx.hasDerivAt).div_const 2).div_const K
    have hdt : HasDerivAt (fun τ => K*flankAmplitudeFloor (b τ x))
        (K*(deriv flankAmplitudeFloor (b t x)*
          (((deriv (fun τ => L τ x) t-deriv (fun τ => R τ x) t)/2)/K))) t :=
      by simpa only [Function.comp_apply] using (hf.hasDerivAt.comp t Ht).const_mul K
    have hdx : HasDerivAt (fun y => K*flankAmplitudeFloor (b t y))
        (K*(deriv flankAmplitudeFloor (b t x)*
          ((deriv (L t) x-deriv (R t) x)/2/K))) x :=
      by simpa only [Function.comp_apply] using (hf.hasDerivAt.comp x Hx).const_mul K
    rw [funext (fun τ => ha τ x),funext (ha t),hdt.deriv,hdx.deriv]
    dsimp [DL,DR]
    field_simp [hK.ne']
    ring
  have hS (s : ℝ) (hs : |s| ≤ |DL|+|DR|) : |s/2| ≤ T := by
    rw [abs_div,abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    linarith [hs,hDL,hDR]
  have hsum := hS (DL+DR) (abs_add_le DL DR)
  have hdiff := hS (DL-DR) (by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le DL (-DR))
  change |(deriv (fun τ => m τ x) t+c*deriv (m t) x)+
    v*(deriv (fun τ => a τ x) t+c*deriv (a t) x)|/a t x ≤
      (1+|v| *|deriv flankAmplitudeFloor (b t x)|)*(T)/K
  rw [hmD,haD]
  have hpos : K ≤ a t x := physicalTwoFlankAmplitude_ge φ hφ r hr hK t x
  apply (div_le_div_of_nonneg_left (abs_nonneg _) hK hpos).trans
  apply div_le_div_of_nonneg_right _ hK.le
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,← mul_assoc,add_mul,one_mul]
  exact add_le_add hsum (mul_le_mul_of_nonneg_left hdiff (mul_nonneg (abs_nonneg _) (abs_nonneg _)))


end KS.Stability


