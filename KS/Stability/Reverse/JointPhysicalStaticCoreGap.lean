import KS.Stability.Reverse.JointStaticCoreTruncation
import KS.Stability.Reverse.JointNormalizedFreeTest
import KS.Stability.Reverse.JointNormalizedCoreForm
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Transport the normalized full-line gap into the physical model cell, using
the same H² test and both free physical traces. -/
theorem reverse_joint_physical_static_core_gap {κ C : ℝ} (hk : 0<κ) (cp : 0≤C) :
    ∃ B : ℝ,0≤B ∧ ∀ (w b v : ℝ → ℝ) (ν H : ℝ),0≤H →
    Continuous w → Continuous b → Continuous v →
    (∀ x,H≤|x| → |b x|≤C*Real.exp (-κ*|x|) ∧ |v x|≤C*Real.exp (-κ*|x|)) →
    (∀ (G : ℝ → ℝ),ContDiff ℝ 1 G → (∀ l u,AbsolutelyContinuousOnInterval (deriv G) l u) →
      Integrable (fun x => (deriv (deriv G) x)^2) →
      ν*((G 0)^2+(deriv G 0)^2+(∫ x,(deriv (deriv G) x)^2))≤
        ∫ x,w x*(deriv (deriv G) x)^2+b x*(deriv G x)^2+v x*(G x)^2) →
    ∀ (ξ k : ℝ),0<k → ∀ (F : ℝ → ℝ),ContDiff ℝ 1 F →
    let l := ξ-H/k
    let u := ξ+H/k
    let y := fun x => k*(x-ξ)
    AbsolutelyContinuousOnInterval (deriv F) l u → IntervalIntegrable (fun x => (deriv (deriv F) x)^2) volume l u →
    let E := ∫ x in l..u,(deriv (deriv F) x)^2
    (ν-B*Real.exp (-(κ/2)*H))*(k^3*(F ξ)^2+k*(deriv F ξ)^2+E)≤
      ∫ x in l..u,w (y x)*(deriv (deriv F) x)^2+k^2*b (y x)*(deriv F x)^2+k^4*v (y x)*(F x)^2 := by
  obtain ⟨B,hB,T⟩ := reverse_joint_static_core_truncation hk cp
  refine ⟨B,hB,?_⟩
  intro w b v ν H hp cw cb cv tail gap ξ k kp F cf l u y ac iq E
  have Hk : 0≤H/k := div_nonneg hp kp.le
  have hx : ξ∈Icc l u := ⟨sub_le_self ξ Hk,le_add_of_nonneg_right Hk⟩
  have lu := hx.1.trans hx.2
  obtain ⟨G,cg,ad,vals,sl,dd,ig,energy⟩ := reverse_joint_affine_core_extension F lu cf ac iq
  let G₀ := fun z => G (ξ+k⁻¹*z)
  obtain ⟨cn,an,iN⟩ := reverse_joint_normalized_free_test G k ξ kp cg ad ig
  have P := T w b v ν H hp cw cb cv tail gap G₀ cn (an (-H) H) iN.intervalIntegrable
  obtain ⟨form,norm⟩ := reverse_joint_normalized_core_form G w b v k ξ H kp
  let ν₀ := ν-B*Real.exp (-(κ/2)*H)
  have L := mul_le_mul_of_nonneg_left P (pow_nonneg kp.le 3)
  change k^3*(ν₀*((G₀ 0)^2+(deriv G₀ 0)^2+(∫ z in (-H)..H,(deriv (deriv G₀) z)^2)))≤_ at L
  rw [mul_left_comm (k^3) ν₀,norm,form,vals hx,sl hx] at L
  have ds : deriv (deriv G)=ᵐ[volume.restrict (Ioc l u)] deriv (deriv F) := by
    filter_upwards [ae_restrict_of_ae dd,ae_restrict_mem measurableSet_Ioc] with x dx mem
    rw [dx,indicator_of_mem mem]
  have eg : (∫ x in l..u,(deriv (deriv G) x)^2)=E := by
    dsimp only [E]; rw [intervalIntegral.integral_of_le lu,intervalIntegral.integral_of_le lu]
    exact integral_congr_ae (ds.mono (fun _ q => congrArg (fun z : ℝ => z^2) q))
  rw [eg] at L
  apply L.trans_eq
  rw [intervalIntegral.integral_of_le lu,intervalIntegral.integral_of_le lu]
  apply integral_congr_ae
  filter_upwards [ds,ae_restrict_mem measurableSet_Ioc] with x dx mem
  have h : x∈Icc l u := ⟨mem.1.le,mem.2⟩
  rw [dx,vals h,sl h]
end KS.Stability
