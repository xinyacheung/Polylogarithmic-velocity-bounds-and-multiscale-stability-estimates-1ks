import KS.Stability.Reverse.JointCoreDistanceTraces
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace KS.Stability

/-- Convert the two actual Schur-sector controls, each retaining its completed
affine square, into the particular full-line curvature-and-free-trace margin. -/
theorem reverse_joint_schur_free_margin {θₑ θₒ cₑ cₒ Mₑ Mₒ : ℝ}
    (te : 0<θₑ) (to' : 0<θₒ) (ce : 0<cₑ) (co : 0<cₒ) (me : 0≤Mₑ) (mo : 0≤Mₒ) :
    let ν := min (min (θₑ/(1+2*Mₑ)) (cₑ/2)) (min (θₒ/(1+2*Mₒ)) (cₒ/2))
    0<ν ∧ ∀ (Dₑ Dₒ Qₑ Qₒ a₀ a₁ sₑ sₒ : ℝ),0≤Dₑ → 0≤Dₒ →
      sₑ^2≤Mₑ*Dₑ → sₒ^2≤Mₒ*Dₒ →
      θₑ*Dₑ+cₑ*(a₀+sₑ)^2≤Qₑ → θₒ*Dₒ+cₒ*(a₁+sₒ)^2≤Qₒ →
      ν*(a₀^2+a₁^2+2*(Dₑ+Dₒ))≤2*(Qₑ+Qₒ) := by
  intro ν
  have ep : 0<1+2*Mₑ := by positivity
  have op : 0<1+2*Mₒ := by positivity
  have np : 0<ν := lt_min (lt_min (div_pos te ep) (by positivity)) (lt_min (div_pos to' op) (by positivity))
  refine ⟨np,?_⟩
  intro Dₑ Dₒ Qₑ Qₒ a₀ a₁ sₑ sₒ de do' se so' qe qo
  have sector (θ c M D Q a s : ℝ) (mp : 0<1+2*M) (dp : 0≤D)
      (nθ : ν≤θ/(1+2*M)) (nc : ν≤c/2) (shift : s^2≤M*D)
      (b : θ*D+c*(a+s)^2≤Q) : ν*(a^2+D)≤Q := by
    have A : a^2+D≤(1+2*M)*D+2*(a+s)^2 := by nlinarith only [sq_nonneg (a+2*s),shift]
    have Kθ := (le_div_iff₀ mp).mp nθ
    nlinarith only [mul_le_mul_of_nonneg_left A np.le,mul_le_mul_of_nonneg_right Kθ dp,
      mul_le_mul_of_nonneg_right (by linarith only [nc] : 2*ν≤c) (sq_nonneg (a+s)),b]
  have Ee := sector θₑ cₑ Mₑ Dₑ Qₑ a₀ sₑ ep de ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _)) se qe
  have Oo := sector θₒ cₒ Mₒ Dₒ Qₒ a₁ sₒ op do' ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) so' qo
  nlinarith only [Ee,Oo,mul_nonneg np.le (sq_nonneg a₀),mul_nonneg np.le (sq_nonneg a₁)]
end KS.Stability
