import KS.Stability.Localization.BurgersCenteredCurrent
open Set MeasureTheory Filter
namespace KS.Stability
/-- Fixed temperature against the same physical smoothed potential in both
currents. The remaining errors are exactly the time and spatial jet errors
measured in L2 and L4 respectively. -/
theorem local_centered_gibbs_test_expansion {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (τ p : ℝ) (temp : 0<τ)
    (w χ χt χx E ψt ψx St Sx : Z→ℝ) :
    let T := fun z => E z*(χt z+χ z*(ψt z-St z)/τ)
    let X := fun z => E z*(χx z+χ z*(ψx z-Sx z)/τ)
    let v := fun z => w z-p
    let η := fun z => (v z)^2/2
    let f := fun z => (v z)^3/3
    let b := fun z => ψt z+p*ψx z-p^2/2
    let q := fun z => ψx z-p
    let tErr := fun z => St z+(w z)^2/2
    let xErr := fun z => Sx z-w z
    let D := fun z => χt z+p*χx z
    let J := fun z => η z*D z+f z*χx z
    let B := fun z => χ z*(b z+(v z)^2/2)+τ*D z
    let Q := fun z => χ z*(η z*(b z+(v z)^2/2)+f z*(q z-v z))+τ*J z
    (∫ z,T z+p*X z ∂μ)=0 →
    0≤(∫ z,η z*(T z+p*X z)+f z*X z ∂μ) →
    (∫ z,E z*(B z-χ z*(tErr z+p*xErr z)) ∂μ)=0 ∧
    0≤(∫ z,E z*(Q z-χ z*(η z*tErr z+(p*η z+f z)*xErr z)) ∂μ) := by
  intro T X v η f b q tErr xErr D J B Q mass ent
  have B_eq (z : Z) : E z*(B z-χ z*(tErr z+p*xErr z))=τ*(T z+p*X z) := by
    dsimp only [T,X,v,b,tErr,xErr,D,B]
    field_simp [temp.ne']; ring
  have Q_eq (z : Z) : E z*(Q z-χ z*(η z*tErr z+(p*η z+f z)*xErr z))=τ*(η z*(T z+p*X z)+f z*X z) := by
    dsimp only [T,X,v,η,f,b,q,tErr,xErr,D,J,Q]
    field_simp [temp.ne']; ring
  constructor
  · simp only [B_eq,integral_const_mul,mass,mul_zero]
  · simp only [Q_eq,integral_const_mul]
    exact mul_nonneg temp.le ent
end KS.Stability
