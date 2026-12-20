import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
open Set Filter
open scoped NNReal ContDiff Topology
namespace KS.Stability
noncomputable def hLUnitBump : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
noncomputable def hLCut (t y w s z : ℝ) : ℝ :=
  hLUnitBump ((s-t)/w)*hLUnitBump ((z-y)/w)

theorem HL_cut_core {t y w s z : ℝ} (hw : 0<w)
    (ht : |s-t|≤w) (hz : |z-y|≤w) : hLCut t y w s z=1 := by
  have one (q : ℝ) (hq : |q|≤w) : hLUnitBump (q/w)=1 := by
    apply hLUnitBump.one_of_mem_closedBall
    change dist (q/w) 0≤1
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hw]
    exact (div_le_one hw).mpr hq
  simp only [hLCut,one _ ht,one _ hz,mul_one]

theorem HL_cut_derivatives :
    ∃ K : ℝ,0≤K ∧ ∀ {w : ℝ},0<w → ∀ t y s z : ℝ,
      let χ := hLCut t y w
      let S := (s-t)/w
      let Z := (z-y)/w
      let du := deriv (hLUnitBump : ℝ → ℝ)
      let ct := du S/w*hLUnitBump Z
      let cx := hLUnitBump S*(du Z/w)
      0≤χ s z ∧ χ s z≤1 ∧ HasDerivAt (fun v => χ v z) ct s ∧ HasDerivAt (χ s) cx z ∧
      |ct|≤K/w ∧ |cx|≤K/w ∧ (ct≠0 ∨ cx≠0 → w≤|s-t| ∨ w≤|z-y|) := by
  let β := hLUnitBump
  have smooth : ContDiff ℝ 2 (β : ℝ → ℝ) := β.contDiff
  have cont := smooth.continuous_deriv (by simp)
  obtain ⟨K,bnd⟩ := (isCompact_Icc (a:=(-2:ℝ)) (b:=2)).exists_bound_of_continuousOn cont.continuousOn
  have B (v : ℝ) : |deriv (β : ℝ → ℝ) v|≤max K 0 := by
    by_cases h : |v|≤2
    · exact (bnd v (abs_le.mp h)).trans (le_max_left ..)
    · have eq : (β : ℝ → ℝ)=ᶠ[𝓝 v] (fun _ => 0) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (lt_of_not_ge h)] with z hz
        exact β.zero_of_le_dist (by change 2≤dist z 0; simpa only [Real.dist_eq,sub_zero] using hz.le)
      rw [eq.deriv_eq,deriv_const,abs_zero]; exact le_max_right ..
  refine ⟨max K 0,le_max_right ..,?_⟩
  intro w hw t y s z χ S Z du ct cx
  have d (v c : ℝ) : HasDerivAt (fun q => β ((q-c)/w)) (du ((v-c)/w)/w) v := by
    have H := ((smooth.differentiable (by simp) _).hasDerivAt).comp v (((hasDerivAt_id v).sub_const c).div_const w)
    simpa only [Function.comp_def,id_eq,mul_one_div] using H
  have zbd (v) : |β v|≤1 := (abs_of_nonneg β.nonneg).trans_le β.le_one
  have dbd (v) : |du v/w|≤max K 0/w := by
    rw [abs_div,abs_of_pos hw]; exact div_le_div_of_nonneg_right (B v) hw.le
  refine ⟨mul_nonneg β.nonneg β.nonneg,(mul_le_mul β.le_one β.le_one β.nonneg zero_le_one).trans_eq (one_mul _),
    (d s t).mul_const _,(d z y).const_mul _,?_,?_,?_⟩
  · dsimp only [ct]; rw [abs_mul]
    exact (mul_le_mul (dbd S) (zbd Z) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  · dsimp only [cx]; rw [abs_mul]
    exact (mul_le_mul (zbd S) (dbd Z) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · intro nonzero
    by_contra! h
    have zero (v : ℝ) (hv : |v|<w) : du (v/w)=0 := by
      have hh := β.eventuallyEq_one_of_mem_ball (x:=v/w) (by
        change dist (v/w) 0<1
        rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hw]
        exact (div_lt_one hw).mpr hv)
      exact hh.deriv_eq.trans (deriv_const _ _)
    rcases nonzero with T|X
    · exact T (by dsimp only [ct,S]; rw [zero _ h.1]; simp)
    · exact X (by dsimp only [cx,Z]; rw [zero _ h.2]; simp)
end KS.Stability

