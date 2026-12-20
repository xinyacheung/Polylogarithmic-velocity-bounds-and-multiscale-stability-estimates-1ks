import KS.Stability.FiniteIntervals.HLClippedQuarter
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
/-- A fixed outer length works for every shorter scale. The terminal binary
length and its number of doublings are both eliminated from the conclusion. -/
theorem finite_HL_clipped_cutoff :
    ∃ B C : ℝ, 1≤B ∧ 1≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p epoch a b u v x₀ h ρ A : ℝ), a≤b → u≤v → 0<h → 0<ρ → ρ≤1 → 0<a-4*ρ^4 → 0≤A →
      let H := physicalKSGalileanHeight φ hφ p epoch
      let M := (ρ^3)⁻¹
      let K := B/ρ^4+B/ρ^6+M^2/2
      let Δ := H b x₀-twoFootEnvelopeIn (H b) h u v x₀
      x₀∈Ioo (u+4*h*M) (v-4*h*M) →
      (∀ t∈Icc (a-4*ρ^4) b,∀ z∈Icc (u-8*ρ) (v+8*ρ),
        |physicalKSGalileanVelocity φ hφ p epoch t z|≤M) →
      ∃ s : ℝ, |s|≤M ∧ ∀ ε : ℝ, ρ^2≤ε → ∀ t∈Icc a b,∀ x∈Icc u v,∀ (r Q D₀ : ℝ), ρ≤r → 2*r≤Q →
        let k := (2:ℝ)^((4:ℝ)⁻¹)
        let T := (r/ρ)^((4:ℝ)⁻¹)
        let q := fun i : ℕ => (2:ℝ)^i*r
        let τ := fun i : ℕ => min ((T*k^i)^5) ((T*k^i)^4/ε)
        let g := fun i : ℕ => t-ρ^4*τ i
        let D := Δ+2*K*(b-t)+2*M*|x-x₀|+(x-x₀)^2/(2*h)
        0≤D₀ → D≤D₀ → a≤t-ρ^3*Q/ε →
        x∈Ioo (u+(3*Q/ε+2*Q)) (v-(3*Q/ε+2*Q)) →
        (∀ i : ℕ, q i≤Q → ∀ y∈({x+q i,x+r-q i} : Set ℝ),
          ρ^2*(finiteProtectedHLValue (H (g i)) u v (t-g i) y-H t y)≤
            A*(Real.sqrt (τ i*Real.log (2+τ i))+ε^2*τ i)) →
        |(H t (x+r)-H t x)/r-s|≤4*D₀/Q+Q/h+|x-x₀|/h+
          ((1+8*A+2*C)/(ρ^3*T))/(1-k⁻¹)+(Real.log (Q/r)/Real.log 2)*((1+2*A)*ε/ρ^3) := by
  obtain ⟨B,C,hB,hC,init⟩ := finite_HL_clipped_quarter
  refine ⟨B,C,hB,hC,?_⟩
  intro φ hφ p epoch a b u v x₀ h ρ A hab huv hh hρ hρ₁ past hA H M K Δ hx₀ cap
  obtain ⟨s,hs,S⟩ := init φ hφ p epoch a b u v x₀ h ρ A hab huv hh hρ hρ₁ past hA hx₀ cap
  refine ⟨s,hs,?_⟩
  intro ε hedge t ht x hx r Q D₀ hr rQ k T q τ g D hD₀ Dbound old space lower
  have rp := hρ.trans_le hr
  have ep : 0<ε := (sq_pos_of_pos hρ).trans_le hedge
  obtain ⟨n,large,small,near,logn⟩ := finite_HL_terminal_dyadic r Q rp rQ
  change 2*r≤q n at large
  change q n≤Q at small
  change Q<2*q n at near
  have qpos : 0<q n := (mul_pos (by norm_num) rp).trans_le large
  have Qp := qpos.trans_le small
  have old' : a≤t-ρ^3*(q n)/ε := old.trans (sub_le_sub_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left small (pow_nonneg hρ.le 3)) ep.le) _)
  have bd : 3*(q n)/ε+2*(q n)≤3*Q/ε+2*Q := by gcongr
  have box : x∈Ioo (u+(3*(q n)/ε+2*(q n))) (v-(3*(q n)/ε+2*(q n))) :=
    ⟨(add_le_add_right bd _).trans_lt space.1,space.2.trans_le (sub_le_sub_left bd _)⟩
  have J := S ε hedge t ht x hx r hr n large old' box (fun i hi => lower i
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi.le) rp.le).trans small))
  let m := (H t (x+r)-H t x)/r
  change |m-(s-(x-x₀)/h)|≤2*(D/q n+q n/(2*h))+((1+8*A+2*C)/(ρ^3*T))/(1-k⁻¹)+(n:ℝ)*((1+2*A)*ε/ρ^3) at J
  have bound : D/q n≤2*D₀/Q := by
    apply (div_le_div_iff₀ qpos Qp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right Dbound Qp.le,mul_le_mul_of_nonneg_left near.le hD₀]
  have arc : 2*(q n/(2*h))≤Q/h := by
    rw [show 2*(q n/(2*h))=q n/h by ring]
    exact div_le_div_of_nonneg_right small hh.le
  have coef : 0≤(1+2*A)*ε/ρ^3 := by positivity
  have sh : m-s=(m-(s-(x-x₀)/h))-(x-x₀)/h := by ring
  change |m-s|≤_
  rw [sh]
  have triangle := abs_sub (m-(s-(x-x₀)/h)) ((x-x₀)/h)
  rw [abs_div,abs_of_pos hh] at triangle
  have f : 2*(2*D₀/Q)=4*D₀/Q := by ring
  linarith only [J,bound,arc,mul_le_mul_of_nonneg_right logn coef,triangle,f]
end KS.Stability
