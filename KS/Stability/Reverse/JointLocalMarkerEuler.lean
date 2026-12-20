import KS.Stability.Reverse.JointLocalFreeFeetTransfer
open Set
namespace KS.Stability

/-- Every mesh step of a fixed-grid marker uses a true finite minimizing
foot. A receiver margin M T suffices for the entire polygonal construction.
The velocity bound is read only inside this single protected box. -/
theorem reverse_joint_local_marker_euler (H : ℝ → ℝ → ℝ)
    {a b h T g M : ℝ} (ab : a≤b) (_hp : 0<h) (tp : 0<T) (mp : 0≤M)
    (hc : ∀ t∈Icc 0 T, ContinuousOn (H t) (Icc a b))
    (cap : ∀ t∈Icc 0 T,∀ x, |x-g|≤M*T → ∀ f∈Icc a b,
      (∀ z∈Icc a b,shallowForesightAction (H t) h x f≤shallowForesightAction (H t) h x z) →
      |(x-f)/h|≤M) (N : ℕ) (np : 0<N) :
    let τ := T/(N:ℝ)
    ∃ (X f : ℕ→ℝ), X 0=g ∧
      (∀ i≤N, |X i-g|≤M*(i*τ)) ∧
      ∀ i<N, f i∈Icc a b ∧
        (∀ z∈Icc a b,shallowForesightAction (H (i*τ)) h (X i) (f i)≤
          shallowForesightAction (H (i*τ)) h (X i) z) ∧
        X (i+1)=X i+τ*((X i-f i)/h) ∧ |(X i-f i)/h|≤M := by
  intro τ
  have nr : 0<(N:ℝ) := by exact_mod_cast np
  have τp : 0<τ := div_pos tp nr
  have tn : (N:ℝ)*τ = T := by dsimp only [τ]; field_simp
  have tm (i : ℕ) (hi : i≤N) : (i:ℝ)*τ∈Icc 0 T := by
    refine ⟨mul_nonneg (Nat.cast_nonneg _) τp.le,?_⟩
    rw [←tn]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) τp.le
  let foot (i : ℕ) (x : ℝ) : ℝ :=
    if hi : i≤N then Classical.choose
      (isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ab)
        (show ContinuousOn (shallowForesightAction (H (i*τ)) h x) (Icc a b) from
          (hc _ (tm i hi)).add (((continuous_const.sub continuous_id).pow 2).div_const _).continuousOn)) else a
  have sel (i : ℕ) (hi : i≤N) (x : ℝ) :
      foot i x∈Icc a b ∧ ∀ z∈Icc a b,shallowForesightAction (H (i*τ)) h x (foot i x)≤
        shallowForesightAction (H (i*τ)) h x z := by
    dsimp only [foot]; rw [dite_eq_left hi]
    have P := Classical.choose_spec (isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ab)
      (show ContinuousOn (shallowForesightAction (H (i*τ)) h x) (Icc a b) from
        (hc _ (tm i hi)).add (((continuous_const.sub continuous_id).pow 2).div_const _).continuousOn))
    exact ⟨P.1,fun z hz => P.2 hz⟩
  let X : ℕ→ℝ := Nat.rec g (fun i x => x+τ*((x-foot i x)/h))
  have bound (i : ℕ) (hi : i≤N) : |X i-g|≤M*(i*τ) := by
    induction i with
    | zero => simp [X]
    | succ i ih =>
      have le := Nat.le_of_succ_le hi
      have prv := ih le
      have f := sel i le (X i)
      have V := cap _ (tm i le) (X i) (prv.trans (mul_le_mul_of_nonneg_left (tm i le).2 mp)) _ f.1 f.2
      have step : X (i+1)-g=(X i-g)+τ*((X i-foot i (X i))/h) := by change _+_-_=(_-_)+_; ring
      rw [step]
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_of_pos τp,Nat.cast_succ]
      nlinarith only [prv,mul_le_mul_of_nonneg_left V τp.le]
  refine ⟨X,fun i => foot i (X i),rfl,bound,?_⟩
  intro i hi
  obtain ⟨inside,best⟩ := sel i hi.le (X i)
  exact ⟨inside,best,rfl,cap _ (tm i hi.le) _ ((bound i hi.le).trans
    (mul_le_mul_of_nonneg_left (tm i hi.le).2 mp)) _ inside best⟩

end KS.Stability

