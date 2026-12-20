import KS.Stability.FiniteIntervals.HLReentryProtectedJets
open Set SchwartzMap
namespace KS.Stability
/-- The common old physical cap supplies both required true jets at every
level inside the initial physical moving tube, independently of stopping. -/
theorem finite_HL_reentry_tube_jets :
    ∃ J : ℝ,1≤J ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p q epoch a b u v x₀ r k D S s z τ y : ℝ),0<r → 0<k → r^2≤1 → 0<a-4*r^4 →
      let M := (r^3)⁻¹
      let ρ := r/k
      let X := x₀-q*(b-epoch)
      let t := s+ρ^4*τ
      let c := z+ρ*y
      let A := J*(1+k⁻¹^5)
      let U := physicalKSNormalizedVelocity φ hφ (p+q) s (z+(p+q)*(s-epoch)) ρ
      |q|≤M → (∀ t∈Icc (a-4*r^4) b,∀ y∈Icc (u-8*r) (v+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch t y|≤M) →
      a≤b-D → u≤x₀-(S+M*D) → x₀+(S+M*D)≤v →
      t∈Icc (b-D) b → |c-X|≤S → |U τ y|≤A ∧ |iteratedDeriv 2 (U τ) y|≤A := by
  obtain ⟨J,hJ,rule⟩ := finite_HL_reentry_protected_jets
  refine ⟨J,hJ,?_⟩
  intro φ hφ p q epoch a b u v x₀ r k D S s z τ y rp kp r1 past M ρ X t c A U hq old tbuffer left right ht hx
  have sp : 0<ρ := div_pos rp kp
  let Y := c+q*(t-epoch)
  have oldloc : |Y-x₀|≤S+M*D := by
    have dt : |t-b|≤D := abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.1,ht.2]⟩
    rw [show Y-x₀=(c-X)+q*(t-b) by dsimp only [Y,X]; ring]
    apply (abs_add_le ..).trans
    rw [abs_mul]
    exact add_le_add hx (mul_le_mul hq dt (abs_nonneg _) (inv_nonneg.mpr (pow_nonneg rp.le 3)))
  obtain ⟨val,jet⟩ := rule φ hφ p q epoch a b u v s z r ρ τ y sp rp r1 past hq old
    ⟨tbuffer.trans ht.1,ht.2⟩ ⟨by change u≤Y; linarith only [(abs_le.mp oldloc).1,left],by change Y≤v; linarith only [(abs_le.mp oldloc).2,right]⟩
  have rat : ρ/r=k⁻¹ := by dsimp only [ρ]; field_simp [rp.ne',kp.ne']
  rw [rat] at val jet
  have cube : k⁻¹^3≤1+k⁻¹^5 := by
    by_cases small : k⁻¹≤1
    · linarith only [pow_le_one₀ (inv_nonneg.mpr kp.le) small (n:=3),pow_nonneg (inv_nonneg.mpr kp.le) 5]
    · have bound : k⁻¹^3≤k⁻¹^5 := pow_le_pow_right₀ (le_of_not_ge small) (show 3≤5 by decide)
      linarith only [bound]
  exact ⟨val.trans (mul_le_mul_of_nonneg_left cube (zero_le_one.trans hJ)),
    jet.trans (mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hJ))⟩
end KS.Stability
