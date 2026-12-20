import KS.Stability.FiniteIntervals.HLFirstUnitActualFrame
import KS.Stability.FiniteIntervals.HLClippedBirthGeometry
import KS.Stability.FiniteIntervals.HLClippedActualFirst
open Set MeasureTheory SchwartzMap
namespace KS.Stability
/-- Every space-time center of the whole true receiving rectangle comes
from a single shallow old parent and a single previously chosen physical slope.
Its center is aligned with the old target at the genuine terminal target. -/
theorem finite_HL_clipped_physical_slab :
    ∃ A B C J D N : ℝ, 1≤A ∧ 1≤B ∧ 1≤C ∧ 1≤J ∧ 1≤D ∧ 1≤N ∧
      ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p epoch a b u v x₀ h r : ℝ), a≤b → u≤v → 0<h → 0<r → r≤1 → 0<a-4*r^4 →
      let H := physicalKSGalileanHeight φ hφ p epoch
      let M := (r^3)⁻¹
      let _K := B/r^4+B/r^6+M^2/2
      let Δ := H b x₀-twoFootEnvelopeIn (H b) h u v x₀
      let E := (1+8*A+2*C)/(1-((2:ℝ)^((4:ℝ)⁻¹))⁻¹)
      x₀∈Ioo (u+4*h*M) (v-4*h*M) →
      (∀ t∈Icc (a-4*r^4) b,∀ z∈Icc (u-8*r) (v+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch t z|≤M) →
      ∃ q : ℝ, |q|≤M ∧ ∀ (V κ j Q target k Dtime S : ℝ), 1≤V → 0<κ → κ≤1 → 0≤j →
        1≤Q/r → r^2=V^(-(2/3:ℝ)) → h/r^4=V^j → Q/r=V^(j-κ/4) →
        let L := V^(κ/20)
        let W := r*L
        let T := r^4*L
        let σ := V^(-κ)
        let _D₀ := (5+4*B)*(h*M^2*σ)
        let amp := max A (5+4*B)
        let δ := V^(-κ/8)
        let P :=  20^(6/25:ℝ)*(5*amp+1+(3*j/Real.log 2)*(1+2*amp))+(16*j/(κ*Real.log 2))*(1+2*A)*20^(6/25:ℝ)
        let heightCost := max 2 (2*max E P) * 20^(19/25:ℝ)
        let B₀ := 16*(6*max heightCost D+2*(rayKernelCost 3+rayKernelCost 1))
        let rs := r/k
        let s₀ := target-2*T
        let X := x₀-q*(target-epoch)
        let reach := rs*S+M*(rs^4*Dtime)+2*M*T
        let wall := 3*Q/δ+2*Q
        let U := physicalKSNormalizedVelocity φ hφ (p+q) target (X+(p+q)*(target-epoch)) rs
        0<k → 0≤Dtime → 1≤L → r^2*L≤L^(-(6/25:ℝ)) → 2*r*(20*L)≤Q →
        0≤P → 32*N*(2*B₀+12*(16*J)^2)*L^(19/25:ℝ)≤k^5 →
        Δ≤h*M^2*σ → a≤s₀-rs^4*Dtime-r^3*Q/δ → target≤b →
        b-(s₀-rs^4*Dtime)≤h*σ → reach+10*W≤h*M*σ →
        u+wall<x₀-reach-10*W → x₀+reach+10*W<v-wall →
        u≤x₀-reach-11*W → x₀+reach+11*W≤v →
        ∀ t∈Icc (-Dtime) 0,∀ z∈Icc (-S) S,(∫ y in z-k*L/2..z+k*L/2,(U t y)^2)≤1 := by
  obtain ⟨A,B,C,J,D,N,hA,hB,hC,hJ,hD,hN,rule⟩ := finite_HL_clipped_actual_first
  refine ⟨A,B,C,J,D,N,hA,hB,hC,hJ,hD,hN,?_⟩
  intro φ hφ p epoch a b u v x₀ h r hab huv hh hr hr₁ past H M K Δ E xguard cap
  obtain ⟨q,hq,birth⟩ := rule φ hφ p epoch a b u v x₀ h r hab huv hh hr hr₁ past xguard cap
  refine ⟨q,hq,?_⟩
  intro V κ j Q target k Dtime S hV hκ hκ₁ hj hQ eps age outer L W T σ D₀ amp δ P heightCost B₀ rs s₀ X reach wall U hk hd hL anti wid hP price shallow oldtime last recent tube wl wr left right
  apply finite_HL_first_unit_actual_rectangle φ hφ p q epoch target X r k L Dtime S _ hr hk price
  intro t ht z hz
  let s := target+rs^4*t-2*T
  let c := X+rs*z+q*(s-epoch)
  have sp : 0<rs := div_pos hr hk
  have ⟨hs,hc⟩ := finite_HL_first_unit_reach sp ht hz q epoch target X T
  change s∈Icc (s₀-rs^4*Dtime) s₀ at hs
  change |c-(X+q*(s₀-epoch))|≤rs*S+|q| *(rs^4*Dtime) at hc
  have shift : c-x₀=(c-(X+q*(s₀-epoch)))-q*(2*T) := by dsimp [X,s₀]; ring
  have tpos : 0<T := mul_pos (pow_pos hr _) (zero_lt_one.trans_le hL)
  have reachC : |c-x₀|≤reach := by
    rw [shift]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*T)]
    have b₁ := mul_le_mul_of_nonneg_right hq (mul_nonneg (pow_nonneg sp.le 4) hd)
    have b₂ := mul_le_mul_of_nonneg_right hq (by positivity : 0≤2*T)
    dsimp only [reach]; linarith only [hc,b₁,b₂]
  have bounds := abs_le.mp reachC
  have Tpos : 0<T := mul_pos (pow_pos hr _) (zero_lt_one.trans_le hL)
  have hed : r^2≤δ := by rw [eps]; apply Real.rpow_le_rpow_of_exponent_le hV; linarith
  have Qp : 0<Q := by have := (le_div_iff₀ hr).mp hQ; linarith
  have extra : 0≤r^3*Q/δ := div_nonneg (mul_nonneg (pow_nonneg hr.le _) Qp.le) (le_trans (sq_nonneg _) hed)
  have slo : a≤s-r^3*Q/δ := by linarith only [oldtime,hs.1]
  have endT : s+2*T≤b := by dsimp only [s₀] at hs; linarith only [hs.2,last]
  have sb : s≤b := by linarith only [endT,Tpos]
  have Dpos : 0≤D₀ := by dsimp only [D₀,σ]; positivity
  apply birth δ hed s c L Q D₀ P ⟨by linarith only [slo,extra],sb⟩ hL (by linarith only [bounds.1,left]) (by linarith only [bounds.2,right]) endT anti wid Dpos hP slo
  exact finite_HL_clipped_birth_geometry hV hκ hκ₁ hj (zero_le_one.trans hA) (zero_le_one.trans hB) hr hr₁ hh hQ sb eps age outer shallow
    (by linarith only [recent,hs.1]) (by linarith only [reachC,tube]) (by linarith only [wl,bounds.1]) (by linarith only [wr,bounds.2])
end KS.Stability
