import KS.Stability.Reverse.JointFlankActualTailWeights
import KS.Stability.Reverse.JointCenteredCoreSampleJets
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- On the real weak complement the three gauge-square price functions have
weak, spatially local scales. The true two flank windows use relative speed. -/
theorem reverse_joint_weak_shoulder_weights {r₀ r₁ C_U : ℝ} (h₀ : 0≤r₀) (h₁ : r₀<r₁)
    (hPos : 0<1-3*r₁^4/20) (cu : 0≤C_U) :
    ∃ B J₀ : ℝ,0≤B ∧ 1≤J₀ ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (r K M k speed : ℝ)
      (hr : 0<r) (_hK : 0<K) (_hM : K≤M) (_hk : 0<k) {t : ℝ} (_ht : 0<t) (x : ℝ),
      let U := physicalKSHeightSlope φ hφ t
      let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
      let a := deriv (fun y => -(Real.log (w y))/2)
      (∀ y,r⁻¹*(x-y)∈Icc (1:ℝ) 2 → |U y-speed|≤M) →
      (∀ y,(-r)⁻¹*(x-y)∈Icc (1:ℝ) 2 → |U y-speed|≤M) →
      (∀ i, 1 ≤ i → i ≤ 4 → |iteratedDeriv i U x|≤C_U*K*k^i) →
      J₀*(M/K*r⁻¹/k)≤1 →
      146*(a x)^4+36*(deriv a x)^2≤B*k^4 ∧ 72*(a x)^2≤B*k^2 := by
  let A := 1+r₁+C_U
  have rp := h₀.trans h₁.le
  have ap : 1≤A := by dsimp only [A]; linarith
  obtain ⟨B,bp,S⟩ := reverse_joint_flank_actual_tail_weights h₀ h₁ hPos A 1 ap zero_le_one
  obtain ⟨J₀,jp,V⟩ := reverse_joint_centered_core_sample_jets
  refine ⟨4*B,J₀,by positivity,jp,?_⟩
  intro φ hφ r K M k speed hr hK hM hk t ht x U w a left right jets small
  let m := physicalTwoFlankCenter φ hφ r hr t
  let α := physicalTwoFlankAmplitude φ hφ r hr K t
  let v := fun y => (U y-m y)/α y
  let e := M/K*r⁻¹/k
  have mp := hK.trans_le hM
  have ep : 0≤e := by dsimp only [e]; positivity
  have e₁ : e≤1 := ((one_mul e).symm.trans_le (mul_le_mul_of_nonneg_right jp ep)).trans small
  have smp := V φ hφ r K M k speed hr hK hM hk ht x left right e₁
  have ka (y : ℝ) : K≤α y := physicalTwoFlankAmplitude_ge φ hφ r hr hK t y
  have derivs (i : ℕ) (hi : 1 ≤ i) (h4 : i ≤ 4) : |iteratedDeriv i U x/α x|≤A*k^i := by
    rw [abs_div,abs_of_pos (hK.trans_le (ka x)),div_le_iff₀ (hK.trans_le (ka x))]
    apply (jets i hi h4).trans
    have ch : C_U≤A := by dsimp only [A]; linarith
    have p := mul_le_mul ch (ka x) hK.le (zero_le_one.trans ap)
    nlinarith only [mul_le_mul_of_nonneg_right p (pow_nonneg hk.le i)]
  by_cases hv : |v x|≤r₁
  · have act : |v x|≤2*A := hv.trans (by dsimp only [A]; linarith)
    have one (i : ℕ) : J₀*e*k^i≤k^i := by simpa only [one_mul] using mul_le_mul_of_nonneg_right small (pow_nonneg hk.le i)
    have T := S φ hφ r hr hK ht x k 1 1 hk zero_le_one le_rfl zero_le_one le_rfl act derivs
      (fun i hi h4 => ((smp i hi h4).1.trans (one i)).trans (by simpa only [mul_one,one_mul] using mul_le_mul_of_nonneg_right ap (pow_nonneg hk.le i)))
      (fun i hi h4 => ((smp i hi h4).2.trans (one i)).trans_eq (one_mul _).symm)
      (fun i hi h2 => (derivs i hi (by omega)).trans_eq (mul_one _).symm)
    change 146*(a x)^4+36*(deriv a x)^2≤B*k^4*(1+1)^2 ∧ 72*(a x)^2≤B*k^2*(1+1)^2 at T
    constructor <;> linarith only [T.1,T.2]
  · have leftC := (physicalKSFlankSample_spatial_jets φ hφ _ (physicalFlankKernel_spec r hr.ne').1 ht 0).1.continuous
    have rightC := (physicalKSFlankSample_spatial_jets φ hφ _ (physicalFlankKernel_spec (-r) (neg_ne_zero.mpr hr.ne')).1 ht 0).1.continuous
    have cm : Continuous m := (leftC.add rightC).div_const 2
    have cj : Continuous (physicalTwoFlankHalfJump φ hφ r hr t) := (leftC.sub rightC).div_const 2
    have ca : Continuous α := continuous_const.mul (flankAmplitudeFloor_contDiff.continuous.comp (cj.div_const K))
    have cv : Continuous v := ((physicalKSHeightSlope_space_contDiff_four φ hφ ht).continuous.sub cm).div ca (fun y => (hK.trans_le (ka y)).ne')
    have eq : (fun y => -(Real.log (w y))/2)=ᶠ[𝓝 x] fun _ => -(Real.log (17/20))/2 := by
      filter_upwards [cv.abs.continuousAt.tendsto.eventually (Ioi_mem_nhds (lt_of_not_ge hv))] with y hy
      change -(Real.log (flankReferenceProfile r₀ r₁ (v y)))/2=_
      rw [flankReferenceProfile_on_tail h₀ h₁ hy.le]
    have a₀ : a x=0 := eq.deriv_eq.trans (deriv_const _ _)
    have da₀ : deriv a x=0 := by
      have h := eq.iteratedDeriv_eq 2
      simpa only [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero,deriv_const',deriv_const,a] using h
    rw [a₀,da₀]; constructor <;> norm_num <;> positivity
end KS.Stability
