import KS.Stability.FiniteIntervals.HLUpwardClamped
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Uniform rise on all subintervals of length at most L controls a
tilted rise on the entire cell. The additive loss is paid only once. -/
theorem joint_wall_short_rise_chain (U : ℝ→ℝ) {a z B L : ℝ}
    (bp : 0≤B) (lp : 0<L)
    (short : ∀ x∈Icc a z,∀ y∈Icc a z,x≤y → y-x≤L → U y-U x≤B) :
    ∀ x∈Icc a z,∀ y∈Icc a z,x≤y → U y-U x≤B+(B/L)*(y-x) := by
  intro x hx y hy xy
  let R:=y-x
  have rp : 0≤R:=sub_nonneg.mpr xy
  let n:=⌊R/L⌋₊+1
  have np : 0<(n:ℝ):=by dsimp only [n];positivity
  have len : R≤(n:ℝ)*L:=(div_le_iff₀ lp).mp ((Nat.lt_floor_add_one (R/L)).le.trans_eq (by simp [n]))
  have count : (n:ℝ)≤R/L+1:=by dsimp only [n];push_cast;exact add_le_add (Nat.floor_le (div_nonneg rp lp.le)) le_rfl
  let d:=R/(n:ℝ)
  have dp : 0≤d:=div_nonneg rp np.le
  have step : d≤L:=(div_le_iff₀ np).mpr (by simpa only [mul_comm] using len)
  let t:=fun i : ℕ=>x+(i:ℝ)*d
  have endt : t n=y:=by dsimp only [t,d,R];field_simp;ring
  have mono : Monotone t:=fun i j le=>add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (by exact_mod_cast le) dp)
  have incl (i : ℕ) (hi : i≤n) : t i∈Icc a z:=
    ⟨hx.1.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) dp)),(mono hi).trans (endt.trans_le hy.2)⟩
  have paid (i : ℕ) (hi : i≤n) : U (t i)-U x≤(i:ℝ)*B:=by
    induction i with
    | zero => simp [t]
    | succ i ih =>
      have iy:=ih (by omega)
      have advance : t (i+1)-t i=d:=by dsimp only [t];push_cast;ring
      have use:=short _ (incl i (by omega)) _ (incl (i+1) hi) (mono (Nat.le_succ i)) (advance.trans_le step)
      push_cast;linarith only [iy,use]
  have pay:=paid n le_rfl
  rw [endt] at pay
  exact pay.trans ((mul_le_mul_of_nonneg_right count bp).trans_eq (by dsimp only [R];ring))
end KS.Stability