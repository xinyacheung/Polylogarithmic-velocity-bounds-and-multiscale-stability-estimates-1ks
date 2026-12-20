import KS.Stability.PhysicalSpace.FlankJointFields
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- The spatial mean value may use a nearby point depending on time.
Joint continuity of the spatial derivative is enough for the chain. -/
private theorem moving_slice_chain (A : ℝ→ℝ→ℝ) {t v : ℝ}
    (tp : 0<t) (x : ℝ→ℝ) (dx : HasDerivAt x v t)
    (slice : ∀ s>0,ContDiff ℝ 1 (A s))
    (cAt : ContinuousAt (fun p : ℝ×ℝ=>deriv (A p.1) p.2) (t,x t))
    (htD : HasDerivAt (fun s=>A s (x t)) (deriv (fun s=>A s (x t)) t) t) :
    HasDerivAt (fun s=>A s (x s))
      (deriv (fun s=>A s (x t)) t+v*deriv (A t) (x t)) t := by
  have mv (s : ℝ) (sp : 0<s) :
      ∃ y∈uIcc (x t) (x s),A s (x s)-A s (x t)=deriv (A s) y*(x s-x t) := by
    rcases lt_trichotomy (x t) (x s) with h|h|h
    · obtain ⟨y,hy,eq⟩ := exists_deriv_eq_slope (f:=A s) h
        (slice s sp).continuous.continuousOn
        ((slice s sp).differentiable (by decide)).differentiableOn
      exact ⟨y,by simpa only [uIcc_of_le h.le] using Ioo_subset_Icc_self hy,
        ((eq_div_iff (sub_ne_zero.mpr h.ne')).mp eq).symm⟩
    · exact ⟨x t,left_mem_uIcc,by rw [←h,sub_self,sub_self,mul_zero]⟩
    · obtain ⟨y,hy,eq⟩ := exists_deriv_eq_slope (f:=A s) h
        (slice s sp).continuous.continuousOn
        ((slice s sp).differentiable (by decide)).differentiableOn
      have R := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp eq
      refine ⟨y,by simpa only [uIcc_of_ge h.le] using Ioo_subset_Icc_self hy,?_⟩
      linear_combination R
  let y := fun s=>if h : 0<s then (mv s h).choose else x t
  have good (s : ℝ) (hs : 0<s) :
      y s∈uIcc (x t) (x s) ∧ A s (x s)-A s (x t)=deriv (A s) (y s)*(x s-x t) := by
    simpa only [y,dite_eq_left hs] using (mv s hs).choose_spec
  have yb (s : ℝ) : min (x t) (x s)≤y s ∧ y s≤max (x t) (x s) := by
    by_cases h : 0<s
    · exact (good s h).1
    · simp [y,h]
  have xc : Tendsto x (𝓝 t) (𝓝 (x t)) := dx.continuousAt
  have yc : Tendsto y (𝓝 t) (𝓝 (x t)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [min_self] using (tendsto_const_nhds (x:=x t)).min xc)
      (by simpa only [max_self] using (tendsto_const_nhds (x:=x t)).max xc)
      (fun s=>(yb s).1) (fun s=>(yb s).2)
  have D : Tendsto (fun s=>deriv (A s) (y s)) (𝓝 t) (𝓝 (deriv (A t) (x t))) :=
    (show Tendsto (fun p : ℝ×ℝ=>deriv (A p.1) p.2) (𝓝 (t,x t)) _ from cAt).comp
      (tendsto_id.prodMk_nhds yc)
  rw [hasDerivAt_iff_tendsto_slope]
  have d0 := D.mono_left (show 𝓝[≠] t ≤ 𝓝 t from nhdsWithin_le_nhds)
  have H := htD.tendsto_slope.add (dx.tendsto_slope.mul d0)
  refine H.congr' ?_
  have pp : ∀ᶠ s in 𝓝[≠] t,0<s := nhdsWithin_le_nhds (Ioi_mem_nhds tp)
  filter_upwards [pp] with s sp
  have e := (good s sp).2
  simp only [slope_def_field]
  rw [div_mul_eq_mul_div,mul_comm (x s-x t),←e,←add_div]
  congr 1
  ring

/-- Derivative of the true sampled flank along a differentiable receiver.
Only the derivative at the evaluation time is required, so the lemma
also applies at almost every time of a Lipschitz Filippov trajectory. -/
theorem actual_deep_wing_sample_along_path (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) (r : ℝ) (hr : r≠0)
    {t v : ℝ} (tp : 0<t) (x : ℝ→ℝ) (dx : HasDerivAt x v t) :
    let ρ := physicalFlankKernel r hr
    let A := fun s y => physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel ρ y) s
    HasDerivAt (fun s=>A s (x s))
      (deriv (fun s=>A s (x t)) t+v*deriv (A t) (x t)) t := by
  intro ρ A
  have slice (s : ℝ) (sp : 0<s) : ContDiff ℝ 1 (A s) :=
    ((physicalKSFlankSample_spatial_jets φ hφ ρ (physicalFlankKernel_spec r hr).1 sp 0).1).of_le (by decide)
  have c := (physicalFlank_joint_fields_on_rect φ hφ r hr (a:=t/2) (c:=t+1)
    (l:=x t-1) (u:=x t+1) (by linarith : 0<t/2) (by linarith)
    (by linarith)).1 1
  have cAt : ContinuousAt (fun p : ℝ×ℝ=>deriv (A p.1) p.2) (t,x t) := by
    apply (show ContinuousOn (fun p : ℝ×ℝ=>deriv (A p.1) p.2)
      (Icc (t/2) (t+1) ×ˢ Icc (x t-1) (x t+1)) from
      by simpa only [iteratedDeriv_one] using c).continuousAt
    refine prod_mem_nhds (Icc_mem_nhds ?_ ?_) (Icc_mem_nhds ?_ ?_) <;> linarith
  have dt := physicalKSFlankSample_centered_time_deriv φ hφ ρ (x t) tp
  exact moving_slice_chain A tp x dx slice cAt dt.differentiableAt.hasDerivAt

end KS.Stability