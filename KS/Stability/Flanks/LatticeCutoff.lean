import KS.Stability.Reverse.JointIMSScalePayment
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

noncomputable def macroCosineHat (x : ℝ) : ℝ :=
  Real.cos (Real.pi/2*Real.smoothTransition x)*Real.sin (Real.pi/2*Real.smoothTransition (x+1))

theorem macro_cosine_hat_smooth : ContDiff ℝ 3 macroCosineHat:=by
  unfold macroCosineHat
  apply ContDiff.mul
  · exact Real.contDiff_cos.comp (contDiff_const.mul Real.smoothTransition.contDiff)
  · exact Real.contDiff_sin.comp (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)))

theorem macro_cosine_hat_off {x : ℝ} (h : x≤ -1 ∨ 1≤x) : macroCosineHat x=0:=by
  rcases h with h|h
  · have H:=Real.smoothTransition.zero_iff_nonpos.mpr (by linarith only [h] : x+1≤0)
    simp [macroCosineHat,H]
  · simp [macroCosineHat,Real.smoothTransition.one_of_one_le h,Real.cos_pi_div_two]

theorem macro_cosine_hat_compact : HasCompactSupport macroCosineHat:=by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(-1:ℝ)) (b:=1))
  intro x hx
  by_contra h
  have H : x≤ -1 ∨ 1≤x:=by by_contra! contra;exact h ⟨contra.1.le,contra.2.le⟩
  exact hx (macro_cosine_hat_off H)

theorem macro_cosine_hat_pair {x : ℝ} (h : x∈Icc (0:ℝ) 1) :
    (macroCosineHat x)^2+(macroCosineHat (x-1))^2=1:=by
  have tr:=Real.smoothTransition.one_of_one_le (by linarith only [h.1] : 1≤x+1)
  have tl:=Real.smoothTransition.zero_iff_nonpos.mpr (sub_nonpos.mpr h.2)
  simpa only [macroCosineHat,tr,tl,mul_one,mul_zero,Real.sin_pi_div_two,Real.cos_zero,
    sub_add_cancel,one_mul] using Real.cos_sq_add_sin_sq (Real.pi/2*Real.smoothTransition x)

noncomputable def macroFlankLatticeHat (R : ℝ) (i : ℤ) (x : ℝ) : ℝ :=
  macroCosineHat (x/R-i)

theorem macro_flank_lattice_cutoff (R : ℝ) (rp : 0<R) (i : ℤ) :
    ContDiff ℝ 2 (macroFlankLatticeHat R i) ∧ HasCompactSupport (macroFlankLatticeHat R i) ∧
    ∀ x : ℝ,macroFlankLatticeHat R i x≠0 → |x-i*R|<R := by
  have loc (x : ℝ) (h : macroFlankLatticeHat R i x≠0) : |x-i*R|<R:=by
    have H : -(1:ℝ)<x/R-i ∧ x/R-i<1:=by
      constructor
      · by_contra! bad;exact h (macro_cosine_hat_off (Or.inl bad))
      · by_contra! bad;exact h (macro_cosine_hat_off (Or.inr bad))
    rw [abs_lt]
    have a:=mul_lt_mul_of_pos_right H.1 rp
    have b:=mul_lt_mul_of_pos_right H.2 rp
    rw [sub_mul,div_mul_cancel₀ _ rp.ne'] at a b
    constructor <;> linarith only [a,b]
  refine ⟨(macro_cosine_hat_smooth.of_le (by decide)).comp ((contDiff_id.div_const R).sub contDiff_const),?_,loc⟩
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=i*R-R) (b:=i*R+R))
  intro x hx
  have p:=abs_lt.mp (loc x hx)
  constructor <;> linarith only [p.1,p.2]

end KS.Stability

