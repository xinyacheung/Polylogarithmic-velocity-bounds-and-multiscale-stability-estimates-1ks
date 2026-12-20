import KS.Stability.Ritz.TruncatedJets
open Finset
namespace KS.Stability
noncomputable def ritzTailPrice (p j : ℕ) : ℝ := 21^p*((101/100:ℝ)*33)^j/4^33
theorem ritz_potential_truncation (ε : ℝ) (z ζ : ℂ) (ep : 0≤ε) (zp : 0≤z.re) (z1 : z.re≤1)
    (zcap : ‖z‖≤101/100) (cap : ‖ζ‖≤1/2)
    (bound : ∀ n,shockRowMass (shockCoefficients ε z) n≤(1/5:ℝ)^n)
    (x : ℝ) (hx : 0≤x) :
    let l:=ritzTrueLayer ε z ζ
    let P:=fun (p : ℕ) (y : ℝ)=>(-1+(∑' n,shockSpatialLayer ε z ζ 0 n y).re)^p
    let F:=fun p j=>iteratedDeriv j (P p) x
    let S:=fun p j=>(∑ n∈range 33,RitzMode.value (RitzMode.powerLayer l p n) x j).re
    let V:=fun (f : ℕ→ℕ→ℝ)=> -(3/40)*f 4 4-f 1 1/2+(3/40)*f 5 1-(3/40)*ε*f 4 2
    let e:=ritzTailPrice
    |V F-V S|≤(3/40*(e 4 4+e 5 1+ε*e 4 2)+e 1 1/2)*Real.exp (-33*z.re*x) ∧
      |3/10*F 4 2-3/10*S 4 2|≤(3/10*e 4 2)*Real.exp (-33*z.re*x) := by
  intro l P F S V e
  let g:=Real.exp (-33*z.re*x)
  have pay (p j : ℕ) (hj : j≤4) : |F p j-S p j|≤e p j*g :=
    ritz_truncated_physical_jets ε z ζ zp z1 zcap cap bound p j hj x hx
  obtain ⟨L44,U44⟩:=abs_le.mp (pay 4 4 (by decide))
  obtain ⟨L11,U11⟩:=abs_le.mp (pay 1 1 (by decide))
  obtain ⟨L51,U51⟩:=abs_le.mp (pay 5 1 (by decide))
  obtain ⟨L42,U42⟩:=abs_le.mp (pay 4 2 (by decide))
  have A:=mul_le_mul_of_nonneg_left L42 ep
  have B:=mul_le_mul_of_nonneg_left U42 ep
  change _≤_*g ∧ _≤_*g
  dsimp only [V];constructor <;> rw [abs_le] <;> constructor <;> linarith
end KS.Stability
