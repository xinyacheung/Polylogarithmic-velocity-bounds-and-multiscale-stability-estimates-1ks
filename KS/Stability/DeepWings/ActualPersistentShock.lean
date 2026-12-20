import KS.Stability.DeepWings.ActualChordShock
import KS.Stability.Estimates.LipschitzGapComponent
import KS.Stability.Estimates.TwoFootTimeRegularity
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal
namespace KS.Stability

/-- A fixed protected spatial strip of strictly positive deficit fixes
one Lipschitz receiving shock path. At every physical time its endpoints
are genuine minimizers of the same finite short-age value. The choice of
endpoints need not be continuous in time. -/
theorem actual_deep_wing_persistent_shock {H : ℝ → ℝ → ℝ}
    {a b s t h L x y : ℝ} (ab : a≤b) (hp : 0<h) (Lp : 0≤L) (xy : x<y)
    (room : x∈Icc (a+4*h*L) (b-4*h*L)) (K : ℝ≥0)
    (space : ∀ τ∈Icc s t,∀ z∈Icc a b,∀ w∈Icc a b,|H τ z-H τ w|≤L*|z-w|)
    (time : ∀ w∈Icc a b,LipschitzOnWith K (fun τ => H τ w) (Icc s t)) :
    let G := fun τ w => H τ (projIcc a b ab w)
    let C := fun τ => twoFootEnvelope (G τ) h
    let Z := fun τ => h/(y-x)*(C τ y-C τ x+(y^2-x^2)/(2*h))
    (∀ τ∈Icc s t,∀ w∈Icc x y,C τ w<G τ w) →
    (∃ J : ℝ≥0,LipschitzOnWith J Z (Icc s t)) ∧
      ∀ τ∈Icc s t,∃ l∈Icc a b,∃ r∈Icc a b,
        l<x ∧ y<r ∧
        (∀ w∈Icc a b,shallowForesightAction (H τ) h (Z τ) l≤shallowForesightAction (H τ) h (Z τ) w) ∧
          ∀ w∈Icc a b,shallowForesightAction (H τ) h (Z τ) r≤shallowForesightAction (H τ) h (Z τ) w := by
  intro G C Z gap
  have cap (τ : ℝ) (hτ : τ∈Icc s t) := clipped_height_lipschitz ab Lp (space τ hτ)
  have Ct (w : ℝ) : LipschitzOnWith K (fun τ => C τ w) (Icc s t) :=
    twoFootEnvelope_lipschitzOn_time hp cap (fun q _ => time _ (projIcc a b ab q).property)
  refine ⟨?_,?_⟩
  · let scale := h/(y-x)
    let J : ℝ≥0 := ⟨|scale| *((K:ℝ)+(K:ℝ)),by positivity⟩
    refine ⟨J,LipschitzOnWith.of_dist_le_mul ?_⟩
    intro u hu v hv
    have B := ((Ct y).sub (Ct x)).dist_le_mul u hu v hv
    simp only [Real.dist_eq,NNReal.coe_add] at B ⊢
    change |(C u y-C u x)-(C v y-C v x)|≤((K:ℝ)+(K:ℝ))*|u-v| at B
    have E : Z u-Z v=scale*((C u y-C u x)-(C v y-C v x)) := by dsimp only [Z,scale]; ring
    rw [E,abs_mul]
    exact (mul_le_mul_of_nonneg_left B (abs_nonneg scale)).trans_eq (by
      change |scale| * (((K:ℝ)+(K:ℝ))*|u-v|)=(|scale| *((K:ℝ)+(K:ℝ)))*|u-v|
      ring)
  · intro τ hτ
    have Xg := gap τ hτ x ⟨le_rfl,xy.le⟩
    obtain ⟨l,r,lx,xr,cl,cr,ig,att⟩ := twoFootEnvelope_gap_component_feet_of_lipschitz hp (cap τ hτ) Xg
    have yr : y<r := by
      by_contra! h
      exact (gap τ hτ r ⟨xr.le,h⟩).ne cr
    have W := twoFootEnvelope_strict_chord_span hp (cap τ hτ) lx xr Xg att
    have lm : l∈Icc a b := ⟨by linarith only [room.1,W,lx,xr],by linarith only [room.2,lx,show 0≤4*h*L by positivity]⟩
    have rm : r∈Icc a b := ⟨by linarith only [room.1,xr,show 0≤4*h*L by positivity],by linarith only [room.2,W,lx,xr]⟩
    have form := twoFootEnvelope_eq_on_chord hp (cap τ hτ) lx xr att
    have eq : Z τ=h*liftedChordSlope (G τ) h l r := by
      dsimp only [Z]
      change h/(y-x)*(twoFootEnvelope (G τ) h y-twoFootEnvelope (G τ) h x+_)=_
      rw [form y ⟨lx.le.trans xy.le,yr.le⟩,form x ⟨lx.le,xr.le⟩]
      field_simp [hp.ne',(sub_pos.mpr xy).ne']
      ring
    obtain ⟨a₀,b₀⟩ := actual_deep_wing_chord_shock ab hp Lp (space τ hτ) lm rm lx xr att
    rw [eq]
    exact ⟨l,lm,r,rm,lx,yr,a₀,b₀⟩

end KS.Stability
