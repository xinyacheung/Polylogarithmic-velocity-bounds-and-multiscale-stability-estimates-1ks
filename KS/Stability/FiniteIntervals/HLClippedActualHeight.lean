import KS.Stability.FiniteIntervals.HLClippedHeight
import KS.Stability.FiniteIntervals.HLPhysicalAllAgeLower
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
/-- Uniform height oscillation on the true old parent. All dyadic-birth lower comparisons follow from its single protected amplitude cap. -/
theorem finite_HL_clipped_actual_height :
    ∃ A B C : ℝ, 1≤A ∧ 1≤B ∧ 1≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p epoch a b u v x₀ h ρ : ℝ), a≤b → u≤v → 0<h → 0<ρ → ρ≤1 → 0<a-4*ρ^4 →
      let H := physicalKSGalileanHeight φ hφ p epoch
      let M := (ρ^3)⁻¹
      let K := B/ρ^4+B/ρ^6+M^2/2
      let Δ := H b x₀-twoFootEnvelopeIn (H b) h u v x₀
      let k := (2:ℝ)^((4:ℝ)⁻¹)
      let E := (1+8*A+2*C)/(1-k⁻¹)
      x₀∈Ioo (u+4*h*M) (v-4*h*M) →
      (∀ t∈Icc (a-4*ρ^4) b,∀ z∈Icc (u-8*ρ) (v+8*ρ),
        |physicalKSGalileanVelocity φ hφ p epoch t z|≤M) →
      ∃ s : ℝ, |s|≤M ∧ ∀ ε : ℝ, ρ^2≤ε → ∀ t∈Icc a b,∀ (c l j L Q D₀ P : ℝ), 1≤L → j-l≤L →
        2*ρ*L≤Q → 0≤D₀ → 0≤P → a≤t-ρ^3*Q/ε →
        let X := fun z : ℝ => c+ρ*z
        (∀ z∈Icc l j, X z∈Ioo (u+(3*Q/ε+2*Q)) (v-(3*Q/ε+2*Q)) ∧
          Δ+2*K*(b-t)+2*M*|X z-x₀|+(X z-x₀)^2/(2*h)≤D₀ ∧
          ρ^3*(4*D₀/Q+Q/h+|X z-x₀|/h)+(Real.log (Q/ρ)/Real.log 2)*((1+2*A)*ε)
            ≤ P*L^(-(6/25:ℝ))) →
        ∀ x∈Icc l j,∀ y∈Icc l j,
          ρ^2*|(H t (X y)-H t (X x))-s*(ρ*(y-x))|≤max 2 (2*(max E P))*L^(19/25:ℝ) := by
  obtain ⟨A,hA,lower⟩ := finite_HL_physical_all_age_lower
  obtain ⟨B,C,hB,hC,height⟩ := finite_HL_clipped_height
  refine ⟨A,B,C,hA,hB,hC,?_⟩
  intro φ hφ p epoch a b u v x₀ h ρ hab huv hh hp h1 past H M K Δ k E xbuffer cap
  obtain ⟨s,hs,S⟩ := height φ hφ p epoch a b u v x₀ h ρ A hab huv hh hp h1 past (zero_le_one.trans hA) xbuffer cap
  refine ⟨s,hs,?_⟩
  intro ε hedge t ht c l j L Q D₀ P hL diam width hD hP old X geo
  apply S ε hedge t ht c l j L Q D₀ P hL diam width hD hP old geo
  intro z hz d d1 dL R T q τ g i qi y hy
  have ep : 0<ε := (sq_pos_of_pos hp).trans_le hedge
  have rp : 0<R := mul_pos hp (zero_lt_one.trans_le d1)
  have ρR : ρ≤R := le_mul_of_one_le_right hp.le d1
  have rQ : R≤Q := by
    have le := mul_le_mul_of_nonneg_left dL hp.le
    change ρ*d≤Q
    nlinarith only [le,width,mul_nonneg hp.le (zero_le_one.trans hL)]
  have scale := (finite_HL_dyadic_quarter ρ R hp ρR).2.2 i
  have div : R/ρ=d := by dsimp [R]; field_simp
  rw [div] at scale
  change 1≤T*k^i ∧ ρ*(T*k^i)^4=q i at scale
  obtain ⟨age,ub,_,_,_⟩ := finite_HL_quarter_age (T*k^i) ε scale.1 ep
  change 0<τ i at age
  have budget : τ i≤q i/(ρ*ε) := by
    rw [←scale.2,show ρ*(T*k^i)^4/(ρ*ε)=(T*k^i)^4/ε by field_simp [hp.ne',ep.ne']]
    exact ub
  have qp : 0≤q i := mul_nonneg (by positivity) rp.le
  obtain ⟨ag,gt,_,_,geometry⟩ := finite_HL_dyadic_ambient hp ep rp.le rQ qp qi age budget old (geo z hz).1
  have edge := geometry y hy
  change y∈Ioo (u+3*(t-g i)/ρ^3+q i) (v-3*(t-g i)/ρ^3-q i) at edge
  have dt : t-g i=ρ^4*τ i := by dsimp only [g]; ring
  have three : 3*(t-g i)/ρ^3=3*ρ*τ i := by rw [dt]; field_simp [hp.ne']
  rw [three] at edge
  have gap : y∈Ioo (u+2*ρ*τ i) (v-2*ρ*τ i) :=
    ⟨by nlinarith only [edge.1,qp,mul_nonneg hp.le age.le],by nlinarith only [edge.2,qp,mul_nonneg hp.le age.le]⟩
  have endt : g i+ρ^4*τ i=t := by dsimp only [g]; ring
  have hsq : ρ^2≤1 := by nlinarith only [mul_le_mul_of_nonneg_left h1 hp.le,h1]
  have C' := lower φ hφ p epoch (g i) u v y ρ (τ i) hp hsq age (by linarith only [past,ag]) gap
    (by intro w hw x hx; rw [endt] at hw; exact cap w ⟨by linarith only [hw.1,ag],hw.2.trans ht.2⟩ x hx)
  rw [endt,←dt] at C'
  apply C'.trans
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hA)
  exact add_le_add_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg ρ) hedge 2) age.le) _
end KS.Stability
