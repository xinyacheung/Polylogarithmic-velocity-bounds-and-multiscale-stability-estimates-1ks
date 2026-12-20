import KS.Stability.ShockProfiles.SeriesSpatialModes
open Complex Finset
namespace KS.Stability
noncomputable def shockCharacter (z ζ : ℂ) (x : ℝ) (n : ℕ) (k : Fin (n+2)) : ℂ :=
  ζ^k.val*(star ζ)^(n+1-k.val)*Complex.exp (-(shockMode z n k)*(x:ℂ))

theorem shock_series_character_product (z ζ : ℂ) (x : ℝ) {n : ℕ} (i : Fin n)
    (s : Fin (i.val+2)) (t : Fin (n-1-i.val+2)) :
    shockCharacter z ζ x n (shockBin i s t)=
      shockCharacter z ζ x i.val s*shockCharacter z ζ x (n-1-i.val) t := by
  have iv := i.isLt
  have sv := s.isLt
  have tv := t.isLt
  have eqk : n+1-(s.val+t.val)=(i.val+1-s.val)+(n-1-i.val+1-t.val) := by omega
  have bm : shockMode z n (shockBin i s t)=shockMode z i.val s+shockMode z (n-1-i.val) t := by
    dsimp only [shockMode,shockBin]
    rw [eqk];push_cast;ring
  dsimp only [shockCharacter]
  rw [bm,show -(shockMode z i.val s+shockMode z (n-1-i.val) t)*(x:ℂ)=
    -shockMode z i.val s*(x:ℂ)+ -shockMode z (n-1-i.val) t*(x:ℂ) by ring,Complex.exp_add]
  dsimp only [shockBin];rw [eqk,pow_add,pow_add];ring

theorem shock_series_layer_character (ε : ℝ) (z ζ : ℂ) (j n : ℕ) (x : ℝ) :
    shockSpatialLayer ε z ζ j n x=∑ k : Fin (n+2),
      shockCoefficients ε z n k*(-shockMode z n k)^j*shockCharacter z ζ x n k := by
  apply sum_congr rfl;intro k _;dsimp only [shockCharacter];ring

/-- Binned multiplication is exactly pointwise multiplication of the
two finite homogeneous layers at the same shooting and spatial point. -/
theorem shock_series_evaluate_bin_product (ε : ℝ) (z ζ : ℂ) (x : ℝ) {n : ℕ} (i : Fin n) :
    (∑ k : Fin (n+2),(∑ s,∑ t,if shockBin i s t=k then
      shockCoefficients ε z i.val s*shockCoefficients ε z (n-1-i.val) t else 0)*shockCharacter z ζ x n k)=
    shockSpatialLayer ε z ζ 0 i.val x*shockSpatialLayer ε z ζ 0 (n-1-i.val) x := by
  simp only [shock_series_layer_character,pow_zero,mul_one,sum_mul,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl;intro s _
  rw [sum_comm]
  apply sum_congr rfl;intro t _
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,shock_series_character_product]
  ring


end KS.Stability
