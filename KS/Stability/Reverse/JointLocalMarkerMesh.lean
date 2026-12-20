import KS.Stability.Reverse.JointLocalMarkerPolygon
open Set
open scoped BigOperators
namespace KS.Stability

/-- A finite-foot polygon on an arbitrary mesh, with the same local M
Lipschitz bound and exact true-foot velocities at its grid nodes. -/
theorem reverse_joint_local_marker_mesh (H : ℝ → ℝ → ℝ)
    {a b h T g M : ℝ} (ab : a≤b) (hp : 0<h) (tp : 0<T) (mp : 0≤M)
    (hc : ∀ t∈Icc 0 T, ContinuousOn (H t) (Icc a b))
    (cap : ∀ t∈Icc 0 T,∀ x, |x-g|≤M*T → ∀ f∈Icc a b,
      (∀ z∈Icc a b,shallowForesightAction (H t) h x f≤shallowForesightAction (H t) h x z) →
      |(x-f)/h|≤M) (N : ℕ) (np : 0<N) :
    let τ := T/(N:ℝ)
    ∃ (Y : ℝ→ℝ) (v f : ℕ→ℝ), Y 0=g ∧
      (∀ t∈Icc 0 T,∀ s∈Icc 0 T, |Y t-Y s|≤M*|t-s|) ∧
      (∀ i<N, f i∈Icc a b ∧
        (∀ z∈Icc a b,shallowForesightAction (H (i*τ)) h (Y (i*τ)) (f i)≤
          shallowForesightAction (H (i*τ)) h (Y (i*τ)) z) ∧
        v i=(Y (i*τ)-f i)/h) ∧
      ∀ l u m B : ℝ, 0≤l → l≤u → u≤T →
        (∀ i<N, i*τ<u → l<(i+1:ℕ)*τ → v i∈Icc m B) →
        m*(u-l)≤Y u-Y l ∧ Y u-Y l≤B*(u-l) := by
  intro τ
  have nr : 0<(N:ℝ) := by exact_mod_cast np
  have step : 0<τ := div_pos tp nr
  have endt : (N:ℝ)*τ=T := by dsimp only [τ]; field_simp
  obtain ⟨X,f,zero,_,cells⟩ := reverse_joint_local_marker_euler H ab hp tp mp hc cap N np
  let v := fun i => (X i-f i)/h
  let Y := fun t : ℝ => g+∑ i∈Finset.range N,v i*markerElapsed τ i t
  have measure (i j : ℕ) : markerElapsed τ i (j*τ) = if i<j then τ else 0 := by
    dsimp only [markerElapsed]
    split_ifs with ij
    · have h : (i:ℝ)+1≤j := by exact_mod_cast ij
      exact min_eq_right ((show τ≤j*τ-i*τ by nlinarith only [mul_le_mul_of_nonneg_right h step.le]).trans (le_max_left ..))
    · have h : (j:ℝ) ≤ i := by exact_mod_cast (le_of_not_gt ij)
      rw [max_eq_right (sub_nonpos.mpr (mul_le_mul_of_nonneg_right h step.le)),min_eq_left step.le]
  have atNode (j : ℕ) (hj : j≤N) : Y (j*τ)=X j := by
    induction j with
    | zero => simp [Y,zero,markerElapsed,step.le,mul_nonneg (Nat.cast_nonneg _) step.le]
    | succ j ih =>
      have cut (i : ℕ) : markerElapsed τ i ((j+1:ℕ)*τ)=markerElapsed τ i (j*τ)+(if i=j then τ else 0) := by
        rw [measure,measure]; split_ifs <;> first | omega | simp_all
      have ex : Y ((j+1:ℕ)*τ) = Y (j*τ)+v j*τ := by
        dsimp only [Y]
        simp_rw [cut,mul_add]
        rw [Finset.sum_add_distrib]
        simp [Finset.mem_range,Nat.lt_of_succ_le hj,mul_ite]
        ring
      rw [ex,ih (Nat.le_of_succ_le hj),(cells j (Nat.lt_of_succ_le hj)).2.2.1]
      dsimp only [v]; ring
  have bounds (l u m B : ℝ) (hl : 0≤l) (lu : l≤u) (hu : u≤T) :=
    reverse_joint_local_marker_polygon_chord (g:=g) (m:=m) (M:=B) v N step.le lu hl (hu.trans_eq endt.symm)
  have lips (l u : ℝ) (hl : l∈Icc 0 T) (hu : u∈Icc 0 T) (lu : l≤u) : |Y u-Y l|≤M*|u-l| := by
    have H := bounds l u (-M) M hl.1 lu hu.2 (fun i hi _ _ => abs_le.mp (cells i hi).2.2.2)
    rw [abs_of_nonneg (sub_nonneg.mpr lu)]
    exact abs_le.mpr ⟨by linarith only [H.1],H.2⟩
  refine ⟨Y,v,f,by simpa only [Nat.cast_zero,zero_mul,zero] using atNode 0 (Nat.zero_le _),?_,?_,bounds⟩
  · intro l hl u hu
    rcases le_total u l with h|h
    · exact lips u l hu hl h
    · simpa only [abs_sub_comm (Y u),abs_sub_comm u] using lips l u hl hu h
  · intro i hi
    rw [atNode i hi.le]
    exact ⟨(cells i hi).1,(cells i hi).2.1,rfl⟩

end KS.Stability

