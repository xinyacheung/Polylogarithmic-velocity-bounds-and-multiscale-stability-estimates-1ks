import KS.Stability.FiniteIntervals.HLFirstUnitActualFrame
open Set MeasureTheory SchwartzMap
namespace KS.Stability
/-- Uniform physical mass coordinates throughout a translated parent
history. The epoch shift is exact, with no background extension. -/
theorem finite_HL_reentry_orbit_mass (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch s X ρ τ z B : ℝ) (rp : 0<ρ) :
    let V := physicalKSGalileanVelocity φ hφ p epoch
    let U := physicalKSNormalizedVelocity φ hφ p s (X+p*(s-epoch)) ρ
    let t := s+ρ^4*τ
    let c := X+ρ*z
    (∫ x in z-B..z+B,(U τ x)^2)=ρ^5*(∫ y in c-ρ*B..c+ρ*B,(V t y)^2) := by
  intro V U t c
  have sq (x : ℝ) : (U τ x)^2=ρ^6*(V t (X+ρ*x))^2 := by
    rw [show U τ x=ρ^3*V t (X+ρ*x) from finite_HL_first_unit_actual_frame φ hφ p epoch s X ρ τ x]; ring
  simp only [sq,intervalIntegral.integral_const_mul]
  have cv := intervalIntegral.integral_comp_add_mul (fun y => (V t y)^2) (a:=z-B) (b:=z+B) rp.ne' X
  rw [cv,smul_eq_mul,←mul_assoc,show X+ρ*(z-B)=c-ρ*B by dsimp only [c]; ring,show X+ρ*(z+B)=c+ρ*B by dsimp only [c]; ring]
  congr 1; field_simp [rp.ne']
end KS.Stability
