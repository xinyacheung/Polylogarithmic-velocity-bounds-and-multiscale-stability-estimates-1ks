import KS.Stability.Flanks.LatticeCutoff
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem macro_cosine_hat_off_jets {x : ℝ} (h : x∉Icc (-1:ℝ) 1) :
    deriv macroCosineHat x=0 ∧ deriv (deriv macroCosineHat) x=0:=by
  have E : macroCosineHat =ᶠ[𝓝 x] fun _=>0 := Filter.mem_of_superset ((isClosed_Icc.isOpen_compl).mem_nhds h) (fun y hy=>by
    apply macro_cosine_hat_off
    by_contra! contra
    exact hy ⟨contra.1.le,contra.2.le⟩)
  exact ⟨by simpa only [deriv_const] using E.deriv_eq,by simpa only [deriv_const'] using E.deriv.deriv_eq⟩

theorem macro_flank_lattice_jets :
    ∃ B : ℝ,1≤B ∧ ∀ (R : ℝ) (_rp : 0<R) (i : ℤ) (x : ℝ),
      let f:=macroFlankLatticeHat R i
      |deriv f x|≤B/R ∧ |deriv (deriv f) x|≤B/R^2 ∧
      (x/R-i∉Icc (-1:ℝ) 1 → deriv f x=0 ∧ deriv (deriv f) x=0) := by
  let F:=macroCosineHat
  have c : ContDiff ℝ 3 F:=macro_cosine_hat_smooth.of_le (by decide)
  have c':ContDiff ℝ 2 (deriv F):=c.deriv'
  have c'':ContDiff ℝ 1 (deriv (deriv F)):=c'.deriv'
  obtain ⟨a,ha⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (-1:ℝ) 1) c'.continuous.continuousOn
  obtain ⟨b,hb⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (-1:ℝ) 1) c''.continuous.continuousOn
  let B:=max 1 (max a b)
  have B1 : 1≤B:=le_max_left .. 
  refine ⟨B,B1,?_⟩
  intro R rp i x f
  let u:=fun y : ℝ=>y/R-i
  have du (y : ℝ) : HasDerivAt u R⁻¹ y:=by simpa only [u,id_eq,one_div] using (((hasDerivAt_id y).div_const R).sub_const (i:ℝ))
  have D1 : deriv f=fun y=>deriv F (u y)*R⁻¹:=funext (fun y=>((c.differentiable (by decide) (u y)).hasDerivAt.comp y (du y)).deriv)
  have D2 : deriv (deriv f) x=deriv (deriv F) (u x)*(R⁻¹)^2:=by
    rw [D1]
    have H:=((((c'.differentiable (by decide) (u x)).hasDerivAt.comp x (du x)).mul_const R⁻¹).deriv)
    exact H.trans (by ring)
  have z (outside : u x∉Icc (-1:ℝ) 1) : deriv F (u x)=0 ∧ deriv (deriv F) (u x)=0:=macro_cosine_hat_off_jets outside
  have bound : |deriv F (u x)|≤B ∧ |deriv (deriv F) (u x)|≤B:=by
    by_cases h : u x∈Icc (-1:ℝ) 1
    · exact ⟨(ha _ h).trans ((le_max_left ..).trans (le_max_right ..)),(hb _ h).trans ((le_max_right ..).trans (le_max_right ..))⟩
    · simp only [(z h).1,(z h).2,abs_zero,and_self];exact zero_le_one.trans B1
  rw [D2,D1]
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul,abs_inv,abs_of_pos rp,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right bound.1 (inv_nonneg.mpr rp.le)
  · rw [abs_mul,abs_of_nonneg (sq_nonneg R⁻¹),div_eq_mul_inv,←inv_pow]
    exact mul_le_mul_of_nonneg_right bound.2 (sq_nonneg _)
  · intro hn
    simp only [(z hn).1,(z hn).2,zero_mul,and_self]
end KS.Stability

