import KS.Stability.FiniteIntervals.HLClippedCutoff
import KS.Stability.FiniteIntervals.HLPhysicalHeightOscillation
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
/-- Uniform physical height oscillation in a true past box. Common-birth
central lower comparisons and a fixed terminal large-scale loss suffice. -/
theorem finite_HL_clipped_height :
    ∃ B C : ℝ, 1≤B ∧ 1≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p epoch a b u v x₀ h ρ A : ℝ), a≤b → u≤v → 0<h → 0<ρ → ρ≤1 → 0<a-4*ρ^4 → 0≤A →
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
        (∀ z∈Icc l j,∀ d : ℝ,1≤d → d≤L →
          let R := ρ*d
          let T := d^((4:ℝ)⁻¹)
          let q := fun i : ℕ => (2:ℝ)^i*R
          let τ := fun i : ℕ => min ((T*k^i)^5) ((T*k^i)^4/ε)
          let g := fun i : ℕ => t-ρ^4*τ i
          ∀ i : ℕ,q i≤Q → ∀ y∈({X z+q i,X z+R-q i} : Set ℝ),
            ρ^2*(finiteProtectedHLValue (H (g i)) u v (t-g i) y-H t y)≤
              A*(Real.sqrt (τ i*Real.log (2+τ i))+ε^2*τ i)) →
        ∀ x∈Icc l j,∀ y∈Icc l j,
          ρ^2*|(H t (X y)-H t (X x))-s*(ρ*(y-x))|≤max 2 (2*(max E P))*L^(19/25:ℝ) := by
  obtain ⟨B,C,hB,hC,initial⟩ := finite_HL_clipped_cutoff
  refine ⟨B,C,hB,hC,?_⟩
  intro φ hφ p epoch a b u v x₀ h ρ A hab huv hh hρ hρ₁ past hA H M K Δ k E x₀bound cap
  obtain ⟨s,hs,S⟩ := initial φ hφ p epoch a b u v x₀ h ρ A hab huv hh hρ hρ₁ past hA x₀bound cap
  refine ⟨s,hs,?_⟩
  intro ε hedge t ht c l j L Q D₀ P hL dL width hD₀ hP pastQ X budgets lowers
  have ep : 0<ε := (sq_pos_of_pos hρ).trans_le hedge
  have Qp : 0<Q := (mul_pos (by positivity : 0<2*ρ) (zero_lt_one.trans_le hL)).trans_le width
  have buff : 0≤3*Q/ε+2*Q := by positivity
  have within (z : ℝ) (hz : z∈Icc l j) : X z∈Icc u v := by
    obtain ⟨inside,_,_⟩ := budgets z hz
    exact ⟨by linarith only [inside.1,buff],by linarith only [inside.2,buff]⟩
  have htpos : 0<t := past.trans_le ((sub_le_self a (by positivity)).trans ht.1)
  have oldcap (z : ℝ) (hz : z∈Icc l j) := cap t ⟨(sub_le_self a (by positivity)).trans ht.1,ht.2⟩ (X z)
    ⟨by linarith only [(within z hz).1,hρ],by linarith only [(within z hz).2,hρ]⟩
  apply finite_HL_physical_height_oscillation φ hφ p epoch t c ρ l j L s (max E P) htpos hρ hL dL
      (hP.trans (le_max_right ..)) hs oldcap
  intro x hx y hy d1
  let d := y-x
  have dp : 0<d := zero_lt_one.trans_le d1
  have leL : d≤L := by dsimp [d]; linarith only [hy.2,hx.1,dL]
  let R := ρ*d
  have Rp : 0<R := mul_pos hρ dp
  have ρR : ρ≤R := le_mul_of_one_le_right hρ.le d1
  have big : 2*R≤Q := (show 2*R≤2*ρ*L by dsimp [R]; nlinarith only [mul_le_mul_of_nonneg_left leL hρ.le]).trans width
  have geom := budgets x hx
  have ratio : R/ρ=d := by dsimp [R]; field_simp
  have stepProof := S ε hedge t ht (X x) (within x hx) R Q D₀ ρR big hD₀ geom.2.1 pastQ geom.1
  rw [ratio] at stepProof
  specialize stepProof (lowers x hx d d1 leL)
  have point : X x+R=X y := by dsimp [X,R,d]; ring
  rw [point] at stepProof
  have logQ := Real.log_le_log (div_pos Qp Rp) (div_le_div_of_nonneg_left Qp.le hρ ρR)
  have nlog := div_le_div_of_nonneg_right logQ (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  have logPrice := mul_le_mul_of_nonneg_right nlog (show 0≤(1+2*A)*ε by positivity)
  have Tpos := Real.rpow_pos_of_pos dp (4:ℝ)⁻¹
  have kp : 1<k := Real.one_lt_rpow (by norm_num) (by norm_num)
  have den := sub_pos.mpr ((inv_lt_one₀ (zero_lt_one.trans kp)).mpr kp)
  have invd : d^(-(1/4:ℝ))=(d^((4:ℝ)⁻¹))⁻¹ := by rw [Real.rpow_neg dp.le]; norm_num
  have dd : ρ^3*(((1+8*A+2*C)/(ρ^3*d^((4:ℝ)⁻¹)))/(1-k⁻¹))=E*d^(-(1/4:ℝ)) := by
    rw [invd]; dsimp [E]; field_simp [Tpos.ne',hρ.ne',den.ne']
  have cl (z : ℝ) : ρ^3*(z*((1+2*A)*ε/ρ^3))=z*((1+2*A)*ε) := by field_simp [hρ.ne']
  change |(H t (X y)-H t (X x))/R-s|≤4*D₀/Q+Q/h+|X x-x₀|/h+((1+8*A+2*C)/(ρ^3*d^((4:ℝ)⁻¹)))/(1-k⁻¹)+(Real.log (Q/R)/Real.log 2)*((1+2*A)*ε/ρ^3) at stepProof
  have cmp := mul_le_mul_of_nonneg_left stepProof (pow_nonneg hρ.le 3)
  simp only [mul_add,dd,cl] at cmp
  have base := geom.2.2
  rw [mul_add,mul_add] at base
  have ey := mul_le_mul_of_nonneg_right (le_max_left E P) (Real.rpow_nonneg dp.le (-(1/4:ℝ)))
  have pl := mul_le_mul_of_nonneg_right (le_max_right E P) (Real.rpow_nonneg (zero_le_one.trans hL) (-(6/25:ℝ)))
  change ρ^3*|(H t (X y)-H t (X x))/R-s|≤max E P*(d^(-(1/4:ℝ))+L^(-(6/25:ℝ)))
  linarith only [cmp,base,ey,pl,logPrice]
end KS.Stability
