import KS.Stability.Estimates.ReferenceCompositionMagnitude
import KS.Stability.Reverse.JointCenteredSample
import KS.Stability.Flanks.FlankProfileDerivativeSupport

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology BigOperators

namespace KS.Stability

/-- Both sampled parameters obey the same four derivative bounds using only
the velocity oscillation on the two physical sampling windows. -/
theorem reverse_joint_centered_parameter_jets :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : H1)
      (hφ : star (h1ToL2 φ) = h1ToL2 φ) (r : ℝ) (hr : 0 < r)
      (K M speed : ℝ) (_hK : 0 < K) (_hKM : K ≤ M) {t : ℝ} (_ : 0 < t) (x : ℝ)
      (_ : ∀ y, r⁻¹*(x-y) ∈ Icc (1 : ℝ) 2 → |physicalKSHeightSlope φ hφ t y-speed| ≤ M)
      (_ : ∀ y, (-r)⁻¹*(x-y) ∈ Icc (1 : ℝ) 2 → |physicalKSHeightSlope φ hφ t y-speed| ≤ M),
      let a := physicalTwoFlankAmplitude φ hφ r hr K t
      ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        |iteratedDeriv j a x|/a x ≤ C*(M/K*r⁻¹)^j ∧
          |iteratedDeriv j (physicalTwoFlankCenter φ hφ r hr t) x| ≤ C*M*(r⁻¹)^j := by
  let s := Finset.Icc 1 (4 : ℕ)
  let D := fun j => ∫ y, |(schwartzDerivative j unitFlankKernel y).re|
  have hD (j : ℕ) : 0 ≤ D j := integral_nonneg (fun _ => abs_nonneg _)
  let B := 1+∑ j ∈ s, D j
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hD j)
  have hDj (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 4) : D j ≤ B :=
    (Finset.single_le_sum (f := D) (fun j _ => hD j) (Finset.mem_Icc.mpr ⟨hj,hj'⟩)).trans
      (le_add_of_nonneg_left (by norm_num))
  have hbounds (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ x, 0 < j → |iteratedDeriv j flankAmplitudeFloor x| ≤ C := by
    by_cases hj : 0 < j
    · obtain ⟨C,hC,h⟩ := flankAmplitudeFloor_positive_derivatives_bounded j hj
      exact ⟨C,zero_le_one.trans hC,fun x _ => h x⟩
    · exact ⟨0,le_rfl,fun _ h => (hj h).elim⟩
  choose C hC hCj using hbounds
  let A' := ∑ j ∈ s, C j
  have hA' : 0 ≤ A' := Finset.sum_nonneg fun j _ => hC j
  have hA'j (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 4) (x : ℝ) :
      |iteratedDeriv j flankAmplitudeFloor x| ≤ A' :=
    (hCj j x hj).trans (Finset.single_le_sum (f := C) (fun j _ => hC j)
      (Finset.mem_Icc.mpr ⟨hj,hj'⟩))
  refine ⟨15*A'*B^4+B,by positivity,?_⟩
  intro φ hφ r hr K M speed hK hKM t ht x hL hR _actualAmplitude j hj hj'
  let ρL := physicalFlankKernel r hr.ne'
  let ρR := physicalFlankKernel (-r) (neg_ne_zero.mpr hr.ne')
  let L := fun y => physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel ρL y) t
  let R := fun y => physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel ρR y) t
  let b := fun y => ((L y-R y)/2)/K
  let a := physicalTwoFlankAmplitude φ hφ r hr K t
  let k := M/K*r⁻¹
  have hM : 0 < M := lt_of_lt_of_le hK hKM
  have hr0 : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
  have hα : 1 ≤ M/K := (le_div_iff₀ hK).mpr (by simpa using hKM)
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hA0 : 0 < a x := lt_of_lt_of_le hK (physicalTwoFlankAmplitude_ge φ hφ r hr hK t x)
  have hl := (physicalKSFlankSample_spatial_jets φ hφ ρL
    (physicalFlankKernel_spec r hr.ne').1 ht 0).1
  have hr' := (physicalKSFlankSample_spatial_jets φ hφ ρR
    (physicalFlankKernel_spec (-r) (neg_ne_zero.mpr hr.ne')).1 ht 0).1
  have hL₄ : ContDiff ℝ 4 L := hl.of_le (show (4 : ℕ∞ω) ≤ (⊤ : ℕ∞) by decide)
  have hR₄ : ContDiff ℝ 4 R := hr'.of_le (show (4 : ℕ∞ω) ≤ (⊤ : ℕ∞) by decide)
  have hb : ContDiff ℝ 4 b := ((hL₄.sub hR₄).div_const 2).div_const K
  have pair (n : ℕ) (hn : 1≤n) :
      |iteratedDeriv n L x|≤M*(r⁻¹)^n*D n ∧ |iteratedDeriv n R x|≤M*(r⁻¹)^n*D n := by
    have hL' := reverse_joint_centered_sample φ hφ r hr.ne' ht n hn x M speed hM.le hL
    have hR' := reverse_joint_centered_sample φ hφ (-r) (neg_ne_zero.mpr hr.ne') ht n hn x M speed hM.le hR
    have hLx : |iteratedDeriv n L x| ≤ M*(r⁻¹)^n*D n := by
      simpa only [L,ρL,D,abs_of_pos hr] using hL'
    have hRx : |iteratedDeriv n R x| ≤ M*(r⁻¹)^n*D n := by
      simpa only [R,ρR,D,abs_neg,abs_of_pos hr] using hR'
    exact ⟨hLx,hRx⟩
  have hjet (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 4) :
      |iteratedDeriv n b x| ≤ B*k^n := by
    obtain ⟨hLx,hRx⟩ := pair n hn
    have eq : b = fun y => (2*K)⁻¹*(L y-R y) := by
      funext y
      dsimp only [b]
      rw [div_div,div_eq_inv_mul]
    have hSub : iteratedDeriv n (fun y => L y - R y) x = iteratedDeriv n L x-iteratedDeriv n R x :=
      iteratedDeriv_sub
        (hL₄.of_le (by exact_mod_cast hn')).contDiffAt
        (hR₄.of_le (by exact_mod_cast hn')).contDiffAt
    rw [eq,iteratedDeriv_const_mul_field,hSub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2*K)⁻¹)]
    have hsum : |iteratedDeriv n L x-iteratedDeriv n R x| ≤ 2*(M*(r⁻¹)^n*D n) := by
      have hh := abs_add_le (iteratedDeriv n L x) (-(iteratedDeriv n R x))
      rw [abs_neg] at hh
      exact hh.trans (by linarith)
    apply (mul_le_mul_of_nonneg_left hsum (by positivity)).trans
    have hp : M/K ≤ (M/K)^n := by
      simpa only [pow_one] using pow_le_pow_right₀ hα hn
    calc
      _ = (M/K)*(r⁻¹)^n*D n := by ring
      _ ≤ (M/K)^n*(r⁻¹)^n*B := mul_le_mul
        (mul_le_mul_of_nonneg_right hp (pow_nonneg hr0 n))
        (hDj n hn hn') (hD _) (by positivity)
      _ = B*k^n := by dsimp only [k]; rw [mul_pow]; ring
  have h := reference_composition_deriv_bound flankAmplitudeFloor b
    (flankAmplitudeFloor_contDiff.of_le (show (4 : ℕ∞ω) ≤ (⊤ : ℕ∞) by decide)) hb
    x k A' B hk hA' hB (fun n hn hn' => hA'j n hn hn' (b x)) hjet j hj hj'
  have ea : a = fun y => K*flankAmplitudeFloor (b y) := rfl
  constructor
  · have old : |iteratedDeriv j a x|/a x ≤ (15*A'*B^4)*k^j := by
      rw [ea,iteratedDeriv_const_mul_field,abs_mul,abs_of_pos hK]
      apply (div_le_iff₀ hA0).mpr
      have hKa : K ≤ a x := physicalTwoFlankAmplitude_ge φ hφ r hr hK t x
      exact (mul_le_mul_of_nonneg_left h hK.le).trans (by
        rw [mul_comm K]
        exact mul_le_mul_of_nonneg_left hKa (by positivity))
    exact old.trans (mul_le_mul_of_nonneg_right (by linarith : 15*A'*B^4≤15*A'*B^4+B) (pow_nonneg hk j))
  · have eq : physicalTwoFlankCenter φ hφ r hr t = fun y => (2 : ℝ)⁻¹*(L y+R y) := by
      funext y; change (L y+R y)/2=_; rw [div_eq_inv_mul]
    have hAdd : iteratedDeriv j (fun y => L y+R y) x=iteratedDeriv j L x+iteratedDeriv j R x :=
      iteratedDeriv_add (hL₄.of_le (by exact_mod_cast hj')).contDiffAt (hR₄.of_le (by exact_mod_cast hj')).contDiffAt
    rw [eq,iteratedDeriv_const_mul_field,hAdd,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ)⁻¹)]
    obtain ⟨ll,rr⟩ := pair j hj
    have sb := (abs_add_le (iteratedDeriv j L x) (iteratedDeriv j R x)).trans (add_le_add ll rr)
    have b0 : 0≤15*A'*B^4 := by positivity
    have Di := (hDj j hj hj').trans (le_add_of_nonneg_left b0)
    nlinarith only [sb,mul_le_mul_of_nonneg_left Di (mul_nonneg hM.le (pow_nonneg hr0 j))]
end KS.Stability

