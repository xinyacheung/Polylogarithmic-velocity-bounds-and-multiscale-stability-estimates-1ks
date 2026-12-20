import KS.Stability.FiniteIntervals.HLFirstUnitMass
open Set MeasureTheory
namespace KS.Stability
/-- Uniform physical slice estimates supply all centers and all times of a
single fixed receiving parent rectangle in the first normalized variables.
The Galilean center is tracked back to its true birth before any estimates. -/
theorem finite_HL_first_unit_rectangle (V : ℝ → ℝ → ℝ) (q epoch target X r k L D S K : ℝ)
    (hr : 0<r) (hk : 0<k) (price : K≤k^5) :
    let rs := r/k
    let B := k*L/2
    let W := r*L
    let T := r^4*L
    let Z := fun t => target+rs^4*t
    let Y := fun z => X+rs*z
    (∀ t∈Icc (-D) 0,∀ z∈Icc (-S) S,
      let s := Z t-2*T
      let x₀ := Y z+q*(s-epoch)
      let c := x₀-q*(s-epoch)
      r^5*(∫ x in c-W/2..c+W/2,(V (s+2*T) x)^2)≤K) →
    ∀ t∈Icc (-D) 0,∀ z∈Icc (-S) S,
      (∫ y in z-B..z+B,(rs^3*V (Z t) (Y y))^2)≤1 := by
  intro rs B W T Z Y source t ht z hz
  have sp : 0<rs := div_pos hr hk
  let s := Z t-2*T
  let x₀ := Y z+q*(s-epoch)
  have past := source t ht z hz
  change r^5*(∫ x in x₀-q*(s-epoch)-W/2..x₀-q*(s-epoch)+W/2,(V (s+2*T) x)^2)≤K at past
  rw [show x₀-q*(s-epoch)=Y z by dsimp [x₀]; ring,show s+2*T=Z t by dsimp [s]; ring] at past
  have res := finite_HL_first_unit_mass (V (Z t)) r k L (Y z) X K hr hk past price
  change (∫ y in ((Y z-X)/rs)-B..((Y z-X)/rs)+B,(rs^3*V (Z t) (Y y))^2)≤1 at res
  rwa [show (Y z-X)/rs=z by dsimp [Y]; field_simp [sp.ne']; ring] at res
/-- Exact old-parent reach of the receiving-frame center throughout the
normalized rectangle. The drift is paid at the old step's actual speed. -/
theorem finite_HL_first_unit_reach {rs D S t z : ℝ} (rp : 0<rs)
    (ht : t∈Icc (-D) 0) (hz : z∈Icc (-S) S) (q epoch target X T : ℝ) :
    let s₀ := target-2*T
    let s := (target+rs^4*t)-2*T
    let x₀ := X+rs*z+q*(s-epoch)
    let center := X+q*(s₀-epoch)
    s∈Icc (s₀-rs^4*D) s₀ ∧ |x₀-center|≤rs*S+|q| *(rs^4*D) := by
  intro s₀ s x₀ center
  have tlo := mul_le_mul_of_nonneg_left ht.1 (pow_nonneg rp.le 4)
  have thi := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg rp.le 4) ht.2
  have age : s∈Icc (s₀-rs^4*D) s₀ := by dsimp [s,s₀]; constructor <;> linarith only [tlo,thi]
  refine ⟨age,?_⟩
  have pos := mul_nonneg (pow_nonneg rp.le 4) (show 0≤D by linarith only [ht.1,ht.2])
  have absT : |s-s₀|≤rs^4*D := abs_le.mpr ⟨by linarith only [age.1],by linarith only [age.2,pos]⟩
  have shift : x₀-center=rs*z+q*(s-s₀) := by dsimp [x₀,center]; ring
  rw [shift]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_pos rp]
  exact add_le_add (mul_le_mul_of_nonneg_left (abs_le.mpr hz) rp.le) (mul_le_mul_of_nonneg_left absT (abs_nonneg _))
end KS.Stability
