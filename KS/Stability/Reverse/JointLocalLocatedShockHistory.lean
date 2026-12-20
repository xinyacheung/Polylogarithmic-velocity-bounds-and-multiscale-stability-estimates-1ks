import KS.Stability.Estimates.GapSpacetime
import KS.Stability.DeepWings.ActualPersistentShock
import KS.Stability.FiniteIntervals.FrozenChord
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal
namespace KS.Stability

/-- True deep height at a receiving point yields a single persistent
shock path in the earlier finite birth strip. Its two minimizing feet
span at least the full deep strip width, irrespective of branch switches. -/
theorem reverse_joint_local_located_shock_history {H : ℝ → ℝ → ℝ}
    {a b s t h L x R D : ℝ} (ab : a≤b) (st : s≤t) (hp : 0<h)
    (Lp : 0<L) (Rp : 0<R) (Dp : 0<D)
    (room : Icc (x-R) (x+R)⊆Icc (a+4*h*L) (b-4*h*L))
    (K : ℝ≥0)
    (space : ∀ τ∈Icc s t,∀ z∈Icc a b,∀ w∈Icc a b,|H τ z-H τ w|≤L*|z-w|)
    (time : ∀ w∈Icc a b,LipschitzOnWith K (fun τ => H τ w) (Icc s t))
    (height : D≤H t x-twoFootEnvelopeIn (H t) h a b x)
    (budget : 2*(K:ℝ)*(t-s)+2*L*R≤D/2) :
    ∃ Z : ℝ → ℝ, (∃ J : ℝ≥0,LipschitzOnWith J Z (Icc s t)) ∧
      ∀ τ∈Icc s t,|Z τ-x|≤h*L ∧ ∃ l∈Icc a b,∃ r∈Icc a b,l<x-R ∧ x+R<r ∧
        (∀ w∈Icc a b,shallowForesightAction (H τ) h (Z τ) l≤shallowForesightAction (H τ) h (Z τ) w) ∧
          ∀ w∈Icc a b,shallowForesightAction (H τ) h (Z τ) r≤shallowForesightAction (H τ) h (Z τ) w := by
  let G := fun τ w => H τ (projIcc a b ab w)
  let C := fun τ => twoFootEnvelope (G τ) h
  let Z := fun τ => h/((x+R)-(x-R))*(C τ (x+R)-C τ (x-R)+((x+R)^2-(x-R)^2)/(2*h))
  have nx : x-R<x+R := by linarith only [Rp]
  have cy : x∈Icc (x-R) (x+R) := ⟨by linarith only [Rp],by linarith only [Rp]⟩
  have large (τ : ℝ) (hτ : τ∈Icc s t) (w : ℝ) (hw : w∈Icc (x-R) (x+R)) :
      C τ w<G τ w := by
    have footW := room hw
    have q := finiteTwoFoot_deep_gap_of_frozen_chord ab st hp Lp Dp space
      (fun u hu y hy => by
        have A := (time y hy).dist_le_mul u hu t ⟨st,le_rfl⟩
        rwa [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hu.2),neg_sub] at A)
      (room cy) height τ hτ w footW
    have B : |w-x|≤R := abs_le.mpr ⟨by linarith only [hw.1],by linarith only [hw.2]⟩
    rw [twoFootEnvelopeIn_eq_clipped_of_buffer hp ab Lp.le (space τ hτ) footW] at q
    change D-2*(K:ℝ)*(t-τ)-2*L*|w-x|≤H τ w-C τ w at q
    have inside : w∈Icc a b := ⟨by linarith only [footW.1,show 0≤4*h*L by positivity],
      by linarith only [footW.2,show 0≤4*h*L by positivity]⟩
    have gw : G τ w=H τ w := by dsimp only [G]; rw [projIcc_of_mem ab inside]
    rw [gw]
    linarith only [q,mul_le_mul_of_nonneg_left B (show 0≤2*L by positivity),
      mul_le_mul_of_nonneg_left (sub_le_sub_left hτ.1 t) (show 0≤2*(K:ℝ) by positivity),budget,Dp]
  obtain ⟨lip,foots⟩ := actual_deep_wing_persistent_shock ab hp Lp.le nx
    (room ⟨le_rfl,nx.le⟩) K space time large
  refine ⟨Z,lip,?_⟩
  intro τ hτ
  obtain ⟨l,hl,r,hr,left,right,lm,rm⟩ := foots τ hτ
  refine ⟨?_,l,hl,r,hr,left,right,lm,rm⟩
  have cap := clipped_height_lipschitz ab Lp.le (space τ hτ)
  have lim := twoFootEnvelope_space_lipschitz hp cap (x+R) (x-R)
  change |C τ (x+R)-C τ (x-R)|≤L*|(x+R)-(x-R)| at lim
  rw [abs_of_pos (sub_pos.mpr nx)] at lim
  have form : Z τ-x=(h/((x+R)-(x-R)))*(C τ (x+R)-C τ (x-R)) := by
    dsimp only [Z]; field_simp [hp.ne',ne_of_gt (sub_pos.mpr nx)]; ring
  rw [form,abs_mul,abs_of_pos (div_pos hp (sub_pos.mpr nx))]
  apply (mul_le_mul_of_nonneg_left lim (div_pos hp (sub_pos.mpr nx)).le).trans_eq
  field_simp [ne_of_gt (sub_pos.mpr nx)]

end KS.Stability



