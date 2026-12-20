import KS.Stability.FiniteIntervals.HLDyadicBirths
import KS.Stability.FiniteIntervals.HLPhysicalPastSupport
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
/-- Uniform physical shallow estimate consumed by amplitude reduction. The
only analytic premise beyond the old solution's protected amplitude is the
finite central lower error at the explicitly prescribed common births. -/
theorem finite_HL_clipped_quarter :
    ∃ B C : ℝ, 1≤B ∧ 1≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p epoch a b u v x₀ h ρ A : ℝ), a≤b → u≤v → 0<h → 0<ρ → ρ≤1 → 0<a-4*ρ^4 → 0≤A →
      let H := physicalKSGalileanHeight φ hφ p epoch
      let M := (ρ^3)⁻¹
      let K := B/ρ^4+B/ρ^6+M^2/2
      let Δ := H b x₀-twoFootEnvelopeIn (H b) h u v x₀
      x₀∈Ioo (u+4*h*M) (v-4*h*M) →
      (∀ t∈Icc (a-4*ρ^4) b,∀ z∈Icc (u-8*ρ) (v+8*ρ),
        |physicalKSGalileanVelocity φ hφ p epoch t z|≤M) →
      ∃ s : ℝ, |s|≤M ∧ ∀ ε : ℝ, ρ^2≤ε → ∀ t∈Icc a b,∀ x∈Icc u v,∀ r : ℝ, ρ≤r → ∀ n : ℕ,
        let k := (2:ℝ)^((4:ℝ)⁻¹)
        let T := (r/ρ)^((4:ℝ)⁻¹)
        let q := fun i : ℕ => (2:ℝ)^i*r
        let Q := q n
        let τ := fun i : ℕ => min ((T*k^i)^5) ((T*k^i)^4/ε)
        let g := fun i : ℕ => t-ρ^4*τ i
        let D := Δ+2*K*(b-t)+2*M*|x-x₀|+(x-x₀)^2/(2*h)
        2*r≤Q → a≤t-ρ^3*Q/ε →
        x∈Ioo (u+(3*Q/ε+2*Q)) (v-(3*Q/ε+2*Q)) →
        (∀ i<n,∀ y∈({x+q i,x+r-q i} : Set ℝ),
          ρ^2*(finiteProtectedHLValue (H (g i)) u v (t-g i) y-H t y)≤
            A*(Real.sqrt (τ i*Real.log (2+τ i))+ε^2*τ i)) →
        |(H t (x+r)-H t x)/r-(s-(x-x₀)/h)|≤2*(D/Q+Q/(2*h))+
          ((1+8*A+2*C)/(ρ^3*T))/(1-k⁻¹)+n*((1+2*A)*ε/ρ^3) := by
  obtain ⟨B,C,hB,hC,sh⟩ := finite_HL_physical_shallow_dyadic
  refine ⟨B,C,hB,hC,?_⟩
  intro φ hφ p epoch a b u v x₀ h ρ A hab huv hh hρ hρ₁ past hA H M K Δ hx₀ cap
  obtain ⟨s,hs,S⟩ := sh φ hφ p epoch a b u v x₀ h ρ hab huv hh hρ hρ₁ past hx₀ cap
  refine ⟨s,hs,?_⟩
  intro ε hedge t ht x hx r hr n k T q Q τ g D large old space lower
  have he : 0<ε := (sq_pos_of_pos hρ).trans_le hedge
  have rp : 0<r := hρ.trans_le hr
  have rQ : r≤Q := by linarith only [large,rp]
  have qs (i : ℕ) (hi : i<n) : q i≤Q :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi.le) rp.le
  let E := fun i : ℕ => ((1+8*A+2*C)/(T*k^i)+(1+2*A)*ε)/ρ^3
  obtain ⟨Ep,births⟩ := finite_HL_dyadic_births H ρ r ε A C a t u v x Q n hρ hr he hA
    (zero_le_one.trans hC) rQ qs old space lower
  rw [show 3*Q/ε=3*(Q/ε) by ring] at space
  have hQ : 0≤Q/ε := div_nonneg (rp.le.trans rQ) he.le
  have Rmem : x+Q∈Icc u v := ⟨by linarith only [space.1,hQ,rQ,rp],by linarith only [space.2,hQ,rQ,rp]⟩
  have Lmem : x+r-Q∈Icc u v := ⟨by linarith only [space.1,hQ,rQ,rp],by linarith only [space.2,hQ,rQ,rp]⟩
  have pre := S t ht x hx r rp n E Ep large Rmem Lmem births
  obtain ⟨kp,Tp,_⟩ := finite_HL_dyadic_quarter ρ r hρ hr
  change 1<k at kp
  change 1≤T at Tp
  have cg : 0≤(1+8*A+2*C)/(ρ^3*T) := by positivity
  have eq (i : ℕ) : E i=(1+8*A+2*C)/(ρ^3*T)*(k⁻¹)^i+(1+2*A)*ε/ρ^3 := by
    dsimp [E]
    rw [inv_pow]
    field_simp [(zero_lt_one.trans kp).ne', (zero_lt_one.trans_le Tp).ne',hρ.ne']
  have cost := finite_HL_dyadic_error_sum _ _ _ n E cg (inv_nonneg.mpr (zero_lt_one.trans kp).le)
    ((inv_lt_one₀ (zero_lt_one.trans kp)).mpr kp) (fun i _ => (eq i).le)
  change |(H t (x+r)-H t x)/r-(s-(x-x₀)/h)|≤2*(D/Q+Q/(2*h)+(∑ i∈Finset.range n,E i)/2) at pre
  linarith only [pre,cost]
end KS.Stability
