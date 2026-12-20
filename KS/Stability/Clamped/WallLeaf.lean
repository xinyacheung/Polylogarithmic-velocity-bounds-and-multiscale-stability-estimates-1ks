import KS.Stability.Estimates.CanonicalClampedPropagator
import KS.Stability.Estimates.AffineWallCharts
open Set MeasureTheory
open scoped NNReal
namespace KS.Stability
noncomputable def wallLine {T : ℝ≥0} (start p v : ℝ) : C(TimeInterval T,ℝ) :=
  ⟨fun t => p+v*(start+t.val), continuous_const.add (continuous_const.mul (continuous_const.add continuous_subtype_val))⟩
abbrev WallOp := CellL2 →L[ℝ] CellL2
/-- Each leaf operator agrees with evaluation of every energy solution on that
actual affine wall segment. At a join the common unitary cell coordinates agree. -/
inductive WallFlow (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (M : ℝ) (L R : ℝ → ℝ) :
    ℝ → ℝ → WallOp → Prop
  | leaf {a b : ℝ} (hab : a ≤ b) (p v q e : ℝ) (hL : ∀ t ∈ Icc a b,L t=p+v*t)
      (hR : ∀ t ∈ Icc a b,R t=q+e*t) (S : WallOp)
      (identifies : let T : ℝ≥0 := ⟨b-a,sub_nonneg.mpr hab⟩
        let l := wallLine (T := T) a p v
        let d := wallLine (T := T) a q e-l
        ∀ f,(Nonempty (ClampedEvolution φ hφ a l d v (e-v) M f)) ∧
          ∀ W : ClampedEvolution φ hφ a l d v (e-v) M f,
            S f=W.path ⟨T.val,T.property,le_rfl⟩) : WallFlow φ hφ M L R a b S
  | join {a b c : ℝ} {S Q : WallOp} : WallFlow φ hφ M L R a c S →
      WallFlow φ hφ M L R c b Q → WallFlow φ hφ M L R a b (Q.comp S)

theorem clamped_wall_leaf (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (M : ℝ) (L R : ℝ → ℝ)
    (a b p v q e : ℝ) (ha : 0<a) (hab : a ≤ b) (hL : ∀ t ∈ Icc a b,L t=p+v*t)
    (hR : ∀ t ∈ Icc a b,R t=q+e*t) (hw : ∀ t ∈ Icc a b,L t<R t)
    (hM : ∀ t ∈ Icc a b,∀ x ∈ Icc (L t) (R t),deriv (physicalKSHeightSlope φ hφ t) x ≤ M) :
    ∃ S : WallOp,WallFlow φ hφ M L R a b S ∧ ‖S‖ ≤ Real.exp ((1+M)*(b-a)/2) := by
  let T : ℝ≥0 := ⟨b-a,sub_nonneg.mpr hab⟩
  let l := wallLine (T := T) a p v
  let d := wallLine (T := T) a q e-l
  have ht (t : TimeInterval T) : a+t.val ∈ Icc a b := ⟨le_add_of_nonneg_right t.property.1,
    by linarith only [show t.val ≤ b-a from t.property.2]⟩
  have left (t : TimeInterval T) : l t=L (a+t.val) := (hL _ (ht t)).symm
  have width (t : TimeInterval T) : d t=R (a+t.val)-L (a+t.val) := by rw [hR _ (ht t),hL _ (ht t)]; rfl
  have hd (t : TimeInterval T) : 0<d t := (width t) ▸ sub_pos.mpr (hw _ (ht t))
  have cap (t : TimeInterval T) (y : ℝ) (hy : y ∈ Icc 0 1) :
      deriv (physicalKSHeightSlope φ hφ (a+t.val)) (l t+d t*y) ≤ M := by
    apply hM _ (ht t)
    rw [← left]
    exact ⟨le_add_of_nonneg_right (mul_nonneg (hd t).le hy.1),
      by have H := mul_le_mul_of_nonneg_left hy.2 (hd t).le; rw [mul_one] at H
         linarith only [H,width t,left t]⟩
  obtain ⟨S,hS,B⟩ := canonical_clamped_propagator φ hφ a ha l d hd v (e-v) M cap
  let t : TimeInterval T := ⟨T.val,T.property,le_rfl⟩
  refine ⟨S t,.leaf hab p v q e hL hR _ (fun f => ⟨actual_clamped_energy_solution φ hφ a ha l d hd v (e-v) M cap f,
    fun W => hS f W t⟩),?_⟩
  refine (B t).trans_eq ?_
  rw [← Real.exp_half]
end KS.Stability