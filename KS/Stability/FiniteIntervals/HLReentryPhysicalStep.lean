import KS.Stability.FiniteIntervals.HLReentryOrbitMass
open Set MeasureTheory SchwartzMap
namespace KS.Stability
/-- One step of the actual finite-parent rule in physical moving coordinates.
Both the parent and child unit-ball prices belong to the same genuine orbit. -/
theorem finite_HL_reentry_physical_step (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch s X ρ d B l T W A : ℝ) (rp : 0<ρ) (dp : 0<d) :
    let V := physicalKSGalileanVelocity φ hφ p epoch
    let U := physicalKSNormalizedVelocity φ hφ p s (X+p*(s-epoch)) ρ
    (∀ τ∈Icc (-T) 0,∀ z∈Icc (-W) W,
      let t := s+ρ^4*τ
      let c := X+ρ*z
      ρ^5*(∫ x in c-ρ*B..c+ρ*B,(V t x)^2)≤1) →
    (∀ τ∈Icc (-T) 0,∀ z∈Icc (-W) W,|U τ z|≤A ∧ |iteratedDeriv 2 (U τ) z|≤A) →
    ((∀ τ∈Icc (-T) 0,∀ z∈Icc (-W) W,(∫ y in z-B..z+B,(U τ y)^2)≤1) →
      (∀ τ∈Icc (-T) 0,∀ z∈Icc (-W) W,|U τ z|≤A ∧ |iteratedDeriv 2 (U τ) z|≤A) →
      (∫ y in -(l*B)..l*B,(U 0 y)^2)≤d^5) →
    let rn := ρ/d
    let Bn := d*l*B
    rn^5*(∫ x in X-rn*Bn..X+rn*Bn,(V s x)^2)≤1 := by
  intro V U parents jets terminal rn Bn
  have one := terminal (fun τ ht z hz =>
    (finite_HL_reentry_orbit_mass φ hφ p epoch s X ρ τ z B rp).le.trans (parents τ ht z hz)) jets
  have final := finite_HL_reentry_orbit_mass φ hφ p epoch s X ρ 0 0 (l*B) rp
  simp only [zero_sub,zero_add,mul_zero,add_zero] at final
  rw [final] at one
  have width : rn*Bn=ρ*(l*B) := by dsimp [rn,Bn]; field_simp [dp.ne']
  rw [width]
  have result := (div_le_div_of_nonneg_right one (pow_nonneg dp.le 5)).trans_eq (div_self (pow_ne_zero _ dp.ne'))
  change (ρ/d)^5*_≤1
  rwa [div_pow,div_mul_eq_mul_div] 
end KS.Stability
