import KS.Stability.FiniteIntervals.HLQuarterAge
open Set
namespace KS.Stability
/-- One old ambient buffer supplies all births and three-point side buffers
up to physical width Q. Only the original amplitude units enter its size. -/
theorem finite_HL_dyadic_ambient {ρ ε a t u v x Q r d τ : ℝ}
    (hρ : 0<ρ) (he : 0<ε) (hr : 0≤r) (rQ : r≤Q) (_hd : 0≤d) (dQ : d≤Q)
    (ht : 0<τ) (time : τ≤d/(ρ*ε))
    (old : a≤t-ρ^3*Q/ε)
    (space : x∈Ioo (u+(3*Q/ε+2*Q)) (v-(3*Q/ε+2*Q))) :
    let g := t-ρ^4*τ
    a≤g ∧ g<t ∧ x+Q∈Icc u v ∧ x+r-Q∈Icc u v ∧
      ∀ y∈({x+d,x+r-d} : Set ℝ), y∈Ioo (u+3*(t-g)/ρ^3+d) (v-3*(t-g)/ρ^3-d) := by
  intro g
  rw [show 3*Q/ε=3*(Q/ε) by ring] at space
  have P := (le_div_iff₀ (mul_pos hρ he)).mp time
  have span : ρ*τ≤Q/ε := (le_div_iff₀ he).mpr (by nlinarith only [P,dQ])
  have T : ρ^4*τ≤ρ^3*Q/ε := by
    have H := mul_le_mul_of_nonneg_left span (pow_nonneg hρ.le 3)
    convert H using 1 <;> ring
  have pos : 0<ρ^4*τ := by positivity
  have width : (t-g)/ρ^3=ρ*τ := by dsimp [g]; field_simp [hρ.ne']; ring
  have w : 0≤Q/ε := div_nonneg (hr.trans rQ) he.le
  refine ⟨by dsimp [g]; linarith only [old,T],by dsimp [g]; linarith only [pos],?_,?_,?_⟩
  · constructor <;> linarith only [space.1,space.2,w,hr,rQ]
  · constructor <;> linarith only [space.1,space.2,w,hr,rQ]
  · intro y hy
    rw [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rw [mul_div_assoc,width]
    rcases hy with rfl|rfl <;> constructor <;> linarith only [space.1,space.2,span,hr,rQ,dQ]
end KS.Stability
