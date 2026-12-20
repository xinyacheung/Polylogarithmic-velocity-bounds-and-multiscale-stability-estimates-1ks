import KS.Stability.Ritz.ScriptTriangle

open Finset
namespace KS.Stability

theorem ritz_entrywise_form_bound (N : ℕ) (u : ℕ → ℝ) (M : ℕ → ℕ → ℝ)
    {δ : ℝ} (pos : 0 ≤ δ) (bound : ∀ i<N, ∀ j<N, |M i j| ≤ δ) :
    |∑ i ∈ range N, ∑ j ∈ range N, u i*u j*M i j| ≤ δ*N*(∑ i ∈ range N, (u i)^2) := by
  have pair (i j : ℕ) (hi : i ∈ range N) (hj : j ∈ range N) :
      |u i*u j*M i j| ≤ |u i| *(|u j| *δ) := by
    simp only [abs_mul, ←mul_assoc]
    exact mul_le_mul_of_nonneg_left (bound i (mem_range.mp hi) j (mem_range.mp hj)) (by positivity)
  have sum := calc
    |∑ i ∈ range N, ∑ j ∈ range N, u i*u j*M i j| ≤
        ∑ i ∈ range N, |∑ j ∈ range N, u i*u j*M i j| := abs_sum_le_sum_abs ..
    _ ≤ ∑ i ∈ range N, ∑ j ∈ range N, |u i| *(|u j| *δ) := by
      apply sum_le_sum
      intro i hi
      exact (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun j hj => pair i j hi hj))
    _ = δ*(∑ i ∈ range N, |u i|)^2 := by simp only [←mul_sum,←sum_mul]; ring
  have cs : (∑ i ∈ range N, |u i|)^2 ≤ N*(∑ i ∈ range N, (u i)^2) := by
    simpa using sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1:ℝ)) (fun i => |u i|)
  exact sum.trans ((mul_le_mul_of_nonneg_left cs pos).trans_eq (by ring))

/-- Perturbation of the exact Galerkin triangle at mesh 1/128. The
rank term and the separate weight are outside this kernel estimate. -/
theorem ritz_grid_kernel_error (X Y Z u : ℕ → ℝ) {dx dy dz : ℝ}
    (x : ∀ i<4096, |X i| ≤ dx) (y : ∀ i<4096, |Y i| ≤ dy) (z : ∀ i<4096, |Z i| ≤ dz) :
    let g := fun i : ℕ => (i:ℝ)/128
    let δ := max dz (dx+32*dy)
    |(∑ i ∈ range 4096, Z i*(u i)^2)+
      2*(∑ i ∈ range 4096, ∑ j ∈ range i, (X i+(g i-(g j+1/256))*Y i)*u i*u j)| ≤
      δ*4096*(∑ i ∈ range 4096, (u i)^2) := by
  intro g δ
  rw [←shock_ritz_script_triangle 4096 X Y Z g (fun j=>g j+1/256) u]
  have dzp := (abs_nonneg _).trans (z 0 (by decide))
  apply ritz_entrywise_form_bound 4096 u _ (dzp.trans (le_max_left ..))
  intro i hi j hj
  have off (l r : ℕ) (lr : l<r) (high : r<4096) :
      |X r+(g r-(g l+1/256))*Y r| ≤ δ := by
    have a : (l:ℝ)+1 ≤ r := by exact_mod_cast lr
    have b : (r:ℝ)<4096 := by exact_mod_cast high
    have d : |g r-(g l+1/256)| ≤ 32 := by
      dsimp [g]; rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) l]
    exact (abs_add_le ..).trans ((add_le_add (x r high)
      ((abs_mul ..).le.trans (mul_le_mul d (y r high) (abs_nonneg _) (by norm_num)))).trans (le_max_right ..))
  split
  · next ord => exact off i j ord hj
  · split
    · next ord => exact off j i ord hi
    · exact (z i hi).trans (le_max_left ..)

end KS.Stability
