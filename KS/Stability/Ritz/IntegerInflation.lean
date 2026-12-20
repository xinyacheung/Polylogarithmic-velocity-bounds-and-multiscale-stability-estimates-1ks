import KS.Stability.Ritz.ThreeChannels
namespace KS.Stability
/-- Each rounded rank-one update pays at most one pivot per off-diagonal
entry. Three units on the diagonal cover both such errors. -/
theorem ritz_integer_inflation (p : ℤ) (hp : 0<p) (x y z : ℤ) :
    let off:=fun a b : ℤ=>p*(a*b/p)-a*b
    let diag:=fun a : ℤ=>p*(a*a/p+3)-a*a
    |off x y|+|off x z|≤diag x ∧ |off x y|+|off y z|≤diag y ∧
      |off x z|+|off y z|≤diag z := by
  intro off diag
  have B (a b : ℤ) : |off a b|≤p := by
    have H:=Int.emod_add_mul_ediv (a*b) p
    have R:=Int.emod_nonneg (a*b) hp.ne'
    have U:=Int.emod_lt_of_pos (a*b) hp
    dsimp [off];rw [abs_le];constructor <;> linarith only [H,R,U,hp]
  have C (a : ℤ) : 2*p≤diag a := by
    have H:=Int.emod_add_mul_ediv (a*a) p
    have U:=Int.emod_lt_of_pos (a*a) hp
    dsimp [diag];nlinarith only [H,U]
  exact ⟨by linarith only [B x y,B x z,C x],by linarith only [B x y,B y z,C y],by linarith only [B x z,B y z,C z]⟩
end KS.Stability