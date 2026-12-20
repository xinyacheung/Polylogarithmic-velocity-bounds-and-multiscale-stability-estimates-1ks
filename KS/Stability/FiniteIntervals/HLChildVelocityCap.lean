import KS.Stability.FiniteIntervals.HLPhysicalRectangleMass
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
/-- The extra old amplitude needed for the terminal energy cutoff follows
by an exact frame shift and lies within seven old slow widths. -/
theorem finite_HL_child_velocity_cap (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p s x₀ q r L : ℝ) (hr : 0<r) (hL : 1≤L) (hq : |q|≤(r^3)⁻¹) :
    let T := r^4*L
    let W := r*L
    (∀ t∈Icc (s-4*r^4) (s+2*T),∀ x∈Icc (x₀-7*W) (x₀+7*W),
      |physicalKSGalileanVelocity φ hφ p s t x|≤(r^3)⁻¹) →
    ∀ t∈Icc (s-4*(r/2)^4) (s+2*T),∀ x∈Icc (x₀-W-8*(r/2)) (x₀+W+8*(r/2)),
      |physicalKSGalileanVelocity φ hφ (p+q) s t x|≤2*(r^3)⁻¹ := by
  intro T W old t ht x hx
  have lp := zero_lt_one.trans_le hL
  have rW : r≤W := le_mul_of_one_le_right hr.le hL
  have power : (r/2)^4≤r^4 := by nlinarith only [pow_nonneg hr.le 4]
  have rT : r^4≤T := le_mul_of_one_le_right (pow_nonneg hr.le 4) hL
  have time : t∈Icc (s-4*r^4) (s+2*T) := ⟨by linarith only [ht.1,power],ht.2⟩
  have age : |t-s|≤2*T := abs_le.mpr ⟨by nlinarith only [ht.1,rT,pow_nonneg hr.le 4],by linarith only [ht.2]⟩
  have mult := mul_le_mul hq age (abs_nonneg _) (inv_nonneg.mpr (pow_nonneg hr.le 3))
  rw [←abs_mul,show (r^3)⁻¹*(2*T)=2*W by dsimp [T,W]; field_simp [hr.ne']] at mult
  have where' : x+q*(t-s)∈Icc (x₀-7*W) (x₀+7*W) := ⟨by linarith only [hx.1,(abs_le.mp mult).1,rW],by linarith only [hx.2,(abs_le.mp mult).2,rW]⟩
  have same : physicalKSGalileanVelocity φ hφ (p+q) s t x=
      physicalKSGalileanVelocity φ hφ p s t (x+q*(t-s))-q := by
    unfold physicalKSGalileanVelocity
    rw [show x+q*(t-s)+p*(t-s)=x+(p+q)*(t-s) by ring]
    ring
  rw [same]
  exact (abs_sub _ _).trans (by linarith only [old t time _ where',hq])
end KS.Stability
