import KS.Stability.FiniteIntervals.HLHeightModulus
import KS.Stability.FiniteIntervals.HLContactSupport
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- A failed lower comparison on the actual rescaled KS rectangle supplies
one fixed contact, its exact physical pressure, and a quantitative quadratic
support usable on a full finite cap. -/
theorem finite_HL_actual_contact_support (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p epoch x₀ r L a b l h x M E A B : ℝ} (hL : 0<L) (hM : 0≤M) (hE : 0≤E)
    (hab : a<b) (hA : 0<A) (hB : 0≤B) (htime : ∀ t∈Icc a b,0<epoch+r^4*(L*t))
    (hx : x∈Ioo (l+2*(b-a)*M) (h-2*(b-a)*M)) :
    let F := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let e := fun t z => -(L^3)⁻¹*iteratedDeriv 3 (U t) z-(r^2/L)*deriv (U t) z
    (∀ t∈Icc a b,∀ z∈Icc l h, |U t z|≤M ∧ |e t z|≤E) →
    F b x-finiteProtectedHLValue (F a) l h (b-a) x+4*A*Real.sqrt (b-a)+(A+B)*(b-a)<0 →
    ∃ t∈Ioo a b,∃ y∈Ioo l h,
      let m := U t y
      let D := A/Real.sqrt (t-a)+A/Real.sqrt (b-t)+A+B
      D= -e t y ∧ D≤E ∧ |y-x|≤(b-t)*M ∧
      ∀ s∈Ioo a b,∀ z∈Icc l h,b-t≤2*(b-s) →
        F t y+(-(m^2/2)-D)*(s-t)+m*(z-y)-
          ((2*(1+M^2)+A/Real.sqrt (b-t))/(b-t))*((s-t)^2+(z-y)^2)≤F s z := by
  intro F U e cap bad
  let K := M^2/2+E
  have K₀ : 0≤K := by dsimp [K]; positivity
  have mod := finite_HL_height_modulus φ hφ hL hM hE htime cap
  have space (t) (ht : t∈Icc a b) z (hz : z∈Icc l h) y (hy : y∈Icc l h) :
      |F t z-F t y|≤M*|z-y| := by simpa only [sub_self,abs_zero,mul_zero,zero_add] using mod t ht t ht y hy z hz
  have time (t) (ht : t∈Icc a b) s (hs : s∈Icc a b) z (hz : z∈Icc l h) :
      |F t z-F s z|≤K*|t-s| := by simpa only [sub_self,abs_zero,mul_zero,add_zero] using mod s hs t ht z hz z hz
  obtain ⟨t,ht,y,hy,_,contact⟩ := finite_HL_bad_deficit_contact hab hM K₀ hA hB hx space time bad
  let C := finiteProtectedHLValue (F a) l h (b-a) x
  let ψ := finiteProtectedHLParabola C b x (finiteProtectedHLBarrier a b A B)
  let m := -(y-x)/(b-t)
  let D := A/Real.sqrt (t-a)+A/Real.sqrt (b-t)+A+B
  have loc := contact.isLocalMin (prod_mem_nhds (Ioo_mem_nhds ht.1 ht.2) (Icc_mem_nhds hy.1 hy.2))
  have tx : IsLocalMin (fun q => F q y-ψ q y) t :=
    loc.comp_continuous (g:=fun v : ℝ => (v,y)) (continuous_id.prodMk continuous_const).continuousAt
  have xx : IsLocalMin (fun z => F t z-ψ t z) y :=
    loc.comp_continuous (g:=fun z : ℝ => (t,z)) (continuous_const.prodMk continuous_id).continuousAt
  have pos := htime t ⟨ht.1.le,ht.2.le⟩
  have vel : U t y=m := sub_eq_zero.mp (xx.hasDerivAt_eq_zero
    ((hasDerivAt_finiteProtectedHLSlowHeight_space φ hφ hL pos y).sub (finiteProtectedHLParabola_space ht.2)))
  have time₂ := tx.hasDerivAt_eq_zero ((hasDerivAt_finiteProtectedHLSlowHeight_time φ hφ hL pos y).sub
    (finiteProtectedHLParabola_time ht.2 (finiteProtectedHLBarrier_hasDerivAt ht)))
  have eq : (y-x)^2/(2*(b-t)^2)=m^2/2 := by dsimp [m]; field_simp [(sub_pos.mpr ht.2).ne']
  change -(U t y)^2/2- _ - _ - (-((y-x)^2/(2*(b-t)^2))-D)=0 at time₂
  rw [eq,vel] at time₂
  have ed : D= -e t y := by dsimp [e]; linarith only [time₂]
  obtain ⟨um,eb⟩ := cap t ⟨ht.1.le,ht.2.le⟩ y ⟨hy.1.le,hy.2.le⟩
  have mb : |m|≤M := vel ▸ um
  have reach := mb
  dsimp only [m] at reach
  rw [abs_div,abs_neg,abs_of_pos (sub_pos.mpr ht.2)] at reach
  refine ⟨t,ht,y,hy,ed,by linarith only [ed,(abs_le.mp eb).1],by simpa only [mul_comm] using (div_le_iff₀ (sub_pos.mpr ht.2)).mp reach,?_⟩
  intro s hs z hz half
  rw [vel]
  exact finite_HL_contact_support ht hs hz half hA.le mb contact
end KS.Stability


