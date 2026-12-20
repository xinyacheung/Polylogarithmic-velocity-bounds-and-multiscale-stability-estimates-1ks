import KS.Stability.Localization.InteractionSpatialSum
import KS.Stability.Localization.InteractionNormalizePrice
import KS.Stability.Localization.InteractionRemainderJoint
open Set MeasureTheory
namespace KS.Stability
/-- The non-leading interaction current of a fixed band costs only
instantaneous local square/cubic integrals and its two genuine dyadic
coefficients. The positivity bound is used after a real spatial integral. -/
theorem local_interaction_spatial_paid (u : ℕ→ℝ→ℝ) (A ψ ψ' ψ'' : ℝ→ℝ)
    (cu : ∀ i≤2,Continuous (u i)) (cA : Continuous A) (cψ : Continuous ψ) (cψ' : Continuous ψ') (cψ'' : Continuous ψ'')
    {l h a d ℓ e b C den G P : ℝ} (lh : l≤h) (al : a≤l) (hd : h≤d)
    (asl : a≤l+ℓ) (hsd : h+ℓ≤d) (ep : 0≤e) (bp : 0≤b) (cp : 0≤C) (dp : 0<den) (gp : 0≤G) (pp : 0≤P)
    (bounds : ∀ x∈Icc l h,|ψ x|≤C ∧ |ψ' x|≤C*b ∧ |ψ'' x|≤C*b^2 ∧
      |u 0 (x+ℓ)-u 0 x|/den≤G ∧ |A x|/den≤P) :
    let M := fun i => ∫ x in a..d,(u i x)^2
    let N := fun i => Real.sqrt (M i)
    let K := ∫ x in a..d,|u 0 x|^3
    let R := fun x => localInteractionRemainder 1 e (ψ x) (ψ' x) (ψ'' x) (A x)
      (fun i => u i x) (fun i => u i (x+ℓ))
    |(∫ x in l..h,R x)/den|≤C*(G*(6*b*(N 0*N 2)+8*(N 1*N 2)+2*e*(N 0*N 1))+
      P*(4*b^2*(N 0*N 2)+8*b*(N 1*N 2)+4*e*b*(N 0*N 1)+4*M 2+4*e*M 1+(2*b/3)*K)) := by
  intro M N K R
  let Z := fun i x => |u i (x+ℓ)|+|u i x|
  let f := fun i j x => Z i x*Z j x
  let V := fun x => |u 0 (x+ℓ)|^3+|u 0 x|^3
  let S := fun x => (3*b/2)*f 0 2 x+2*f 1 2 x+(e/2)*f 0 1 x
  let T := fun x => b^2*f 0 2 x+2*b*f 1 2 x+e*b*f 0 1 x+f 2 2 x+e*f 1 1 x+(b/3)*V x
  have cz (i : ℕ) (hi : i≤2) : Continuous (Z i) :=
    ((cu i hi).comp (continuous_id.add continuous_const)).abs.add (cu i hi).abs
  have c0 := cu 0 (by decide)
  have f02 := (cz 0 (by decide)).mul (cz 2 (by decide))
  have f12 := (cz 1 (by decide)).mul (cz 2 (by decide))
  have f01 := (cz 0 (by decide)).mul (cz 1 (by decide))
  have f22 := (cz 2 (by decide)).mul (cz 2 (by decide))
  have f11 := (cz 1 (by decide)).mul (cz 1 (by decide))
  have cv : Continuous V := ((c0.comp (continuous_id.add continuous_const)).abs.pow 3).add (c0.abs.pow 3)
  have cs : Continuous S := (((continuous_const.mul f02).add (continuous_const.mul f12)).add (continuous_const.mul f01))
  have ct : Continuous T := ((((((continuous_const.mul f02).add (continuous_const.mul f12)).add (continuous_const.mul f01)).add f22).add
    (continuous_const.mul f11)).add (continuous_const.mul cv))
  have cr : ContinuousOn R (Icc l h) :=
    local_interaction_remainder_cont 1 e ψ ψ' ψ'' A u (fun i x => u i (x+ℓ))
      cψ.continuousOn cψ'.continuousOn cψ''.continuousOn cA.continuousOn (fun i hi => (cu i hi).continuousOn)
      (fun i hi => ((cu i hi).comp (continuous_id.add continuous_const)).continuousOn)
  have cmp (x : ℝ) (hx : x∈Icc l h) : |R x|/den≤C*(G*S x+P*T x) := by
    obtain ⟨k0,k1,k2,hs,ha⟩ := bounds x hx
    have H := local_interaction_normalize_price (fun i => u i x) (fun i => u i (x+ℓ)) _ _ _ _ ep cp bp dp gp pp k0 k1 k2 hs ha
    simpa only [R,Z,S,T,f,V,pow_two] using H
  have mono := intervalIntegral.integral_mono_on (μ:=volume) lh ((cr.abs.div_const den).intervalIntegrable_of_Icc lh)
    ((continuous_const.mul ((continuous_const.mul cs).add (continuous_const.mul ct))).intervalIntegrable _ _) cmp
  change (∫ x in l..h,|R x|/den)≤(∫ x in l..h,C*(G*S x+P*T x)) at mono
  have pS : Continuous (fun x => G*S x) := continuous_const.mul cs
  have pT : Continuous (fun x => P*T x) := continuous_const.mul ct
  rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (pS.intervalIntegrable _ _) (pT.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at mono
  have left : |∫ x in l..h,R x|≤∫ x in l..h,|R x| := by
    simp only [intervalIntegral.integral_of_le lh]; exact abs_integral_le_integral_abs
  obtain ⟨first,second⟩ := local_interaction_spatial_sum u cu lh al hd asl hsd ep bp
  rw [abs_div,abs_of_pos dp]
  exact ((div_le_div_of_nonneg_right left dp.le).trans mono).trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left first gp) (mul_le_mul_of_nonneg_left second pp)) cp)
end KS.Stability