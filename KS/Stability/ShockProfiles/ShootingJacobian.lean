import KS.Stability.ShockProfiles.ShootingContraction
import Mathlib.Analysis.Calculus.MeanValue
open Set Metric
namespace KS.Stability
def shotNewton (f g : ℝ×ℝ → ℝ) (p : ℝ×ℝ) : ℝ×ℝ :=
  (p.1-(0.425*f p-0.06*g p),p.2-(0.055*f p+0.695*g p))
theorem shot_newton_root (f g : ℝ×ℝ → ℝ) (p : ℝ×ℝ)
    (h : shotNewton f g p=p) : f p=0 ∧ g p=0 := by
  have x:=congrArg Prod.fst h
  have y:=congrArg Prod.snd h
  dsimp [shotNewton] at x y
  constructor <;> linarith
theorem shot_newton_column (axis : Bool) {df dg : ℝ}
    (fx : |df-(if axis then 2.33 else 0.196)|≤0.051)
    (gx : |dg-(if axis then -0.187 else 1.425)|≤0.051) :
    ‖(((if axis then 1 else 0)-(0.425*df-0.06*dg),
      (if axis then 0 else 1)-(0.055*df+0.695*dg)):ℝ×ℝ)‖≤1/4 := by
  cases axis <;> simp only [Bool.false_eq_true,ite_true,ite_false,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le] at *
  all_goals constructor <;> constructor <;> linarith
theorem shot_quarter_axis {F : ℝ→ℝ×ℝ} {a b x y : ℝ}
    (hx : x∈Icc a b) (hy : y∈Icc a b)
    (slope : ∀ t∈Icc a b,∃ v : ℝ×ℝ,HasDerivAt F v t ∧ ‖v‖≤1/4) :
    dist (F x) (F y)≤(1/4)*dist x y := by
  let d := deriv F
  have H (t : ℝ) (ht : t∈Icc a b) : HasDerivAt F (d t) t ∧ ‖d t‖≤1/4 := by
    obtain ⟨v,hv,price⟩:=slope t ht
    dsimp only [d];rw [hv.deriv];exact ⟨hv,price⟩
  simpa only [dist_eq_norm] using (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (H t ht).1.hasDerivWithinAt) (fun t ht => (H t ht).2) hy hx
end KS.Stability