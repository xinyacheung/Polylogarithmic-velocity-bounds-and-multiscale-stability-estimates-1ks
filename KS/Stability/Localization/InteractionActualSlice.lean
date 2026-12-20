import KS.Stability.Localization.InteractionSpatialPaid
import KS.Stability.Localization.InteractionSliceProfile
import KS.Stability.Localization.InteractionWeightedPrice
open Set MeasureTheory
namespace KS.Stability
/-- Full lower-jet interaction payment on a genuine time slice. Each
primitive is the height difference of the actual spatial antiderivative.
The weighted sum can be integrated without any measurable choices of maxima. -/
theorem local_interaction_actual_slice :
    ∃ J A : ℝ,0≤J ∧ 0≤A ∧ ∀ (u F : ℝ→ℝ),ContDiff ℝ 4 u → (∀ x,HasDerivAt F (u x) x) →
    ∀ (c B ε C : ℝ),0<B → 0≤ε → 0≤C → ∀ (ψ ψ' ψ'' : ℝ→ℝ),
    Continuous ψ → Continuous ψ' → Continuous ψ'' →
    (∀ x∈Icc (c-B) (c+B), |ψ x|≤C ∧ |ψ' x|≤C*B⁻¹ ∧ |ψ'' x|≤C*(B⁻¹)^2) →
    ∀ (I : Finset ℤ) (ℓ w : ℤ→ℝ),
    (∀ i∈I,((Real.sqrt 2)^i)^2≤ℓ i ∧ ℓ i≤2*((Real.sqrt 2)^i)^2 ∧ 0<ℓ i ∧ ℓ i≤B) →
    (∀ i∈I,0≤w i) →
    let m := ∫ x in c-6*B..c+6*B,(u x)^2
    let d := ∫ x in c-6*B..c+6*B,(deriv (deriv u) x)^2
    let K := ∫ x in c-2*B..c+2*B,|u x|^3
    let v := fun i x => iteratedDeriv i u x
    let R := fun i x => localInteractionRemainder 1 ε (ψ x) (ψ' x) (ψ'' x) (F (x+ℓ i)-F x)
      (fun j => v j x) (fun j => v j (x+ℓ i))
    m≤16 → |∑ i∈I,w i*((∫ x in c-B..c+B,R i x)/Real.sqrt (ℓ i))|≤
      Real.sqrt (∑ i∈I,(w i)^2)*(C*J)*(32*(10+10*A)*(d+(B⁻¹)^4+ε^2)+B⁻¹*K) := by
  obtain ⟨J,A,jp,ap,profile⟩ := local_interaction_slice_profile
  refine ⟨J,A,jp,ap,?_⟩
  intro u F su dF c B ε C bp ep cp ψ ψ' ψ'' cψ cψ' cψ'' cut I ℓ w bands wp m d K v R mass
  have su₂ : ContDiff ℝ 2 u := su.of_le (by norm_num)
  let M := fun i => ∫ x in c-2*B..c+2*B,(v i x)^2
  let N := fun i => Real.sqrt (M i)
  have ss := Real.sqrt_nonneg d
  have d0 : 0≤d := intervalIntegral.integral_nonneg (by linarith only [bp]) (fun x _ => sq_nonneg _)
  have kd : 0≤K := intervalIntegral.integral_nonneg (by linarith only [bp]) (fun x _ => pow_nonneg (abs_nonneg _) 3)
  have b0 := inv_nonneg.mpr bp.le
  obtain ⟨P,G,H,hp,sq,m4,h1,h2,point,p2,g2⟩ := profile u F su₂ dF c B bp I ℓ bands mass
  have cv (i : ℕ) (hi : i≤2) : Continuous (v i) := su.continuous_iteratedDeriv i (by exact_mod_cast (show i≤4 by omega))
  have n0 : N 0≤4 := by simpa only [N,M,v,iteratedDeriv_zero] using m4
  have n1 : N 1≤H := by simpa only [N,M,v,iteratedDeriv_one] using h1
  have n2 : N 2≤Real.sqrt d := by simpa only [N,M,v,show 2=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero] using h2
  have mn (i : ℕ) : 0≤M i := intervalIntegral.integral_nonneg (by linarith only [bp]) (fun x _ => sq_nonneg _)
  have nn (i : ℕ) : 0≤N i := Real.sqrt_nonneg _
  have graw : M 1≤H^2 := (Real.sqrt_le_iff.mp n1).2
  have draw : M 2≤(Real.sqrt d)^2 := (Real.sqrt_le_iff.mp n2).2
  have Fcont : Continuous F := continuous_iff_continuousAt.mpr (fun x => (dF x).continuousAt)
  have sg (i : ℤ) (hi : i∈I) :
      |(∫ x in c-B..c+B,R i x)/Real.sqrt (ℓ i)|≤C*(G i*(6*B⁻¹*(N 0*Real.sqrt d)+8*(H*Real.sqrt d)+2*ε*(N 0*H))+
        P i*(4*(B⁻¹)^2*(N 0*Real.sqrt d)+8*B⁻¹*(H*Real.sqrt d)+4*ε*B⁻¹*(N 0*H)+4*(Real.sqrt d)^2+4*ε*H^2+(2*B⁻¹/3)*K)) := by
    obtain ⟨_,_,li,lb⟩ := bands i hi
    obtain ⟨pi,gi,dom⟩ := point i hi
    have B' (x : ℝ) (hx : x∈Icc (c-B) (c+B)) := And.intro (cut x hx).1 (And.intro (cut x hx).2.1
      (And.intro (cut x hx).2.2 (And.intro (dom x hx).2 (dom x hx).1)))
    have V := local_interaction_spatial_paid v (fun x => F (x+ℓ i)-F x) ψ ψ' ψ'' cv
      ((Fcont.comp (continuous_id.add continuous_const)).sub Fcont) cψ cψ' cψ'' (a:=c-2*B) (d:=c+2*B)
      (ℓ:=ℓ i) (e:=ε) (b:=B⁻¹) (by linarith only [bp] : c-B≤c+B) (by linarith only [bp])
      (by linarith only [bp]) (by linarith only [bp,li]) (by linarith only [lb]) ep b0 cp (Real.sqrt_pos.mpr li) gi pi B'
    change _≤C*(G i*(6*B⁻¹*(N 0*N 2)+8*(N 1*N 2)+2*ε*(N 0*N 1))+
      P i*(4*(B⁻¹)^2*(N 0*N 2)+8*B⁻¹*(N 1*N 2)+4*ε*B⁻¹*(N 0*N 1)+4*M 2+4*ε*M 1+(2*B⁻¹/3)*K)) at V
    apply V.trans
    gcongr
  have W := local_interaction_weighted_price I w G P _ b0 ep hp ss (nn 0) n0 cp jp ap kd wp
    (fun i hi => (point i hi).2.1) (fun i hi => (point i hi).1) sq g2 p2 sg
  simpa only [Real.sq_sqrt d0] using W
end KS.Stability
