import KS.Stability.SeparatedScales.PolylogPathClockPrice
import Mathlib.Algebra.Order.Floor.Ring
open Set
namespace KS.Stability
/-- Uniform in the receiver time: the initial phase belongs to one
fixed early strip, while every later time lies on the exact step grid. -/
theorem polylog_path_time_grid (M t T : ℝ) (mp : 0<M) (late : 2+2/M≤t) (final : t≤T) :
    let h := 2/M
    ∃ (s : ℝ) (N : ℕ),2≤s ∧ s<2+h ∧ s+((N+1:ℕ):ℝ)*h=t ∧
      ((N+1:ℕ):ℝ)≤2+M*T ∧ ∀ i≤N+1,s+(i:ℝ)*h∈Icc 2 t := by
  intro h
  have hp : 0<h := by dsimp [h]; positivity
  let k := ⌊(t-2)/h⌋₊
  have nonneg : 0≤(t-2)/h := div_nonneg (by linarith only [late,hp]) hp.le
  have kl : (k:ℝ)≤(t-2)/h := Nat.floor_le nonneg
  have ku : (t-2)/h<(k:ℝ)+1 := Nat.lt_floor_add_one _
  have kp : 0<k := Nat.floor_pos.mpr ((le_div_iff₀ hp).mpr (by dsimp only [h]; linarith only [late]))
  let s := t-(k:ℝ)*h
  have sl : 2≤s := by dsimp only [s]; linarith only [(le_div_iff₀ hp).mp kl]
  have su : s<2+h := by dsimp only [s]; nlinarith only [(div_lt_iff₀ hp).mp ku]
  refine ⟨s,k-1,sl,su,?_,?_,?_⟩
  · rw [Nat.sub_add_cancel kp]; dsimp only [s]; ring
  · rw [Nat.sub_add_cancel kp]
    have eq : h*M=2 := by dsimp only [h]; field_simp
    have H := mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mp kl) mp.le
    have K := mul_le_mul_of_nonneg_left final mp.le
    have kn : 0≤(k:ℝ) := by positivity
    nlinarith only [H,K,kn,mp.le,congrArg (fun z : ℝ => (k:ℝ)*z) eq]
  · intro i hi
    rw [Nat.sub_add_cancel kp] at hi
    have H := mul_le_mul_of_nonneg_right (show (i:ℝ)≤k by exact_mod_cast hi) hp.le
    exact ⟨sl.trans (le_add_of_nonneg_right (by positivity)),by dsimp only [s]; linarith⟩
end KS.Stability