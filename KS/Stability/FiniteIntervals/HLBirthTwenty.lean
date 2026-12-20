import KS.Stability.FiniteIntervals.HLPhysicalShallowHeight
open Set
namespace KS.Stability
/-- The receiving birth window has diameter twenty slow widths. Applying
the shallow estimate at that diameter changes the height constant by an
explicit fixed factor. -/
theorem finite_HL_birth_twenty {r L x₀ q F : ℝ} (H : ℝ → ℝ)
    (hr : 0<r) (hL : 1≤L)
    (height : ∀ i∈Icc (-10*L) (10*L),∀ j∈Icc (-10*L) (10*L),
      r^2*|(H (x₀+r*j)-H (x₀+r*i))-q*(r*(j-i))|≤F*(20*L)^(19/25:ℝ)) :
    ∀ z∈Icc (x₀-10*(r*L)) (x₀+10*(r*L)),∀ w∈Icc (x₀-10*(r*L)) (x₀+10*(r*L)),
      r^2*|H z-H w-q*(z-w)|≤(F*20^(19/25:ℝ))*L^(19/25:ℝ) := by
  intro z hz w hw
  let i := (w-x₀)/r
  let j := (z-x₀)/r
  have inv {v : ℝ} (hv : v∈Icc (x₀-10*(r*L)) (x₀+10*(r*L))) :
      (v-x₀)/r∈Icc (-10*L) (10*L) :=
    ⟨(le_div_iff₀ hr).mpr (by nlinarith only [hv.1]),(div_le_iff₀ hr).mpr (by nlinarith only [hv.2])⟩
  have G := height i (inv hw) j (inv hz)
  have W : x₀+r*i=w := by dsimp [i]; field_simp [hr.ne']; ring
  have Z : x₀+r*j=z := by dsimp [j]; field_simp [hr.ne']; ring
  have D : r*(j-i)=z-w := by linarith only [W,Z,show r*(j-i)=r*j-r*i by ring]
  rw [W,Z,D,Real.mul_rpow (by norm_num : (0:ℝ)≤20) (zero_le_one.trans hL),←mul_assoc] at G
  exact G
/-- The factor 20 in the diameter changes the large-scale-loss constant
by the reciprocal power and has no effect on the fixed L exponent. -/
theorem finite_HL_twenty_large_scale {L : ℝ} (lp : 0<L) (P : ℝ) :
    (20^(6/25:ℝ)*P)*(20*L)^(-(6/25:ℝ))=P*L^(-(6/25:ℝ)) := by
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤20) lp.le]
  have cancel : (20:ℝ)^(6/25:ℝ)*20^(-(6/25:ℝ))=1 := by rw [←Real.rpow_add (by norm_num : (0:ℝ)<20)]; norm_num
  calc _ = ((20:ℝ)^(6/25:ℝ)*20^(-(6/25:ℝ)))*(P*L^(-(6/25:ℝ))) := by ring
       _ = _ := by rw [cancel,one_mul]
end KS.Stability
