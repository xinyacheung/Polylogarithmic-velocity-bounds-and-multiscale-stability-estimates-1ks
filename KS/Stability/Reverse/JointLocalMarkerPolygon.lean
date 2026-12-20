import KS.Stability.Reverse.JointLocalMarkerEuler
open Set
open scoped BigOperators
namespace KS.Stability

/-- Elapsed time in the ith Euler cell by a given clock, extended by
constants at both ends. -/
noncomputable def markerElapsed (τ : ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  min (max (t-i*τ) 0) τ

theorem reverse_joint_marker_elapsed_sum {τ t : ℝ} (tp : 0≤τ) (N : ℕ)
    (ht : t∈Icc 0 (N*τ)) : ∑ i∈Finset.range N,markerElapsed τ i t=t := by
  have telesc (i : ℕ) : markerElapsed τ i t=max (t-i*τ) 0-max (t-(i+1:ℕ)*τ) 0 := by
    dsimp only [markerElapsed]; rw [Nat.cast_add_one]
    simp only [min_def,max_def]; split_ifs <;> linarith
  simp_rw [telesc]
  have F (i : ℕ) : ∑ j∈Finset.range i,(max (t-j*τ) 0-max (t-(j+1:ℕ)*τ) 0) =
      max t 0-max (t-i*τ) 0 := by
    induction i with
    | zero => simp
    | succ i ih => rw [Finset.sum_range_succ,ih]; ring
  rw [F,max_eq_left ht.1,max_eq_right (sub_nonpos.mpr ht.2),sub_zero]

/-- Every chord of the integrated polygon is a convex weighted sum of
the true mesh slopes touched by that chord, including partial cells.
The weights add exactly to the elapsed physical time. -/
theorem reverse_joint_local_marker_polygon_chord (v : ℕ→ℝ)
    {τ g a b m M : ℝ} (N : ℕ) (tp : 0≤τ) (ab : a≤b) (ha : 0≤a) (hb : b≤N*τ)
    (bounds : ∀ i<N, i*τ<b → a<(i+1:ℕ)*τ → v i∈Icc m M) :
    let Y := fun t => g+∑ i∈Finset.range N,v i*markerElapsed τ i t
    m*(b-a)≤Y b-Y a ∧ Y b-Y a≤M*(b-a) := by
  intro Y
  let w := fun i => markerElapsed τ i b-markerElapsed τ i a
  have nonneg (i : ℕ) : 0≤w i := sub_nonneg.mpr (min_le_min (max_le_max (sub_le_sub_right ab _) le_rfl) le_rfl)
  have sw : ∑ i∈Finset.range N,w i=b-a := by
    dsimp only [w]; rw [Finset.sum_sub_distrib,
      reverse_joint_marker_elapsed_sum tp N ⟨ha.trans ab,hb⟩,
      reverse_joint_marker_elapsed_sum tp N ⟨ha,ab.trans hb⟩]
  have eq : Y b-Y a=∑ i∈Finset.range N,v i*w i := by
    dsimp only [Y,w]; simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]; ring
  have h (i : ℕ) (hi : i∈Finset.range N) : m*w i≤v i*w i ∧ v i*w i≤M*w i := by
    by_cases zero : w i=0
    · simp [zero]
    have room₁ : i*τ<b := by
      by_contra! no
      have wa : markerElapsed τ i a=0 := by simp [markerElapsed,max_eq_right (sub_nonpos.mpr (ab.trans no)),min_eq_left tp]
      have wb : markerElapsed τ i b=0 := by simp [markerElapsed,max_eq_right (sub_nonpos.mpr no),min_eq_left tp]
      exact zero (by dsimp only [w]; rw [wa,wb,sub_self])
    have room₂ : a<(i+1:ℕ)*τ := by
      by_contra! no
      rw [Nat.cast_add_one] at no
      have sat (z : ℝ) (hz : a≤z) : markerElapsed τ i z=τ :=
        min_eq_right ((show τ≤z-i*τ by nlinarith only [no,hz]).trans (le_max_left ..))
      exact zero (by dsimp only [w]; rw [sat a le_rfl,sat b ab,sub_self])
    have z := bounds i (Finset.mem_range.mp hi) room₁ room₂
    exact ⟨mul_le_mul_of_nonneg_right z.1 (nonneg i),mul_le_mul_of_nonneg_right z.2 (nonneg i)⟩
  rw [eq,←sw,Finset.mul_sum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun i hi => (h i hi).1),Finset.sum_le_sum (fun i hi => (h i hi).2)⟩

end KS.Stability
