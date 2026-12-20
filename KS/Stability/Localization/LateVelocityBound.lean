import KS.Stability.Localization.HeightSlicePrimitive
import KS.Stability.Localization.HeightSliceConvergence
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal Topology
namespace KS.Stability
set_option maxHeartbeats 1600000
/-- Uniform convergence of the gauged physical heights and strong fourth
convergence of their actual slopes identify and bound the limit velocity in
the late interior. The auxiliary time-slice subsequence leaves the limit fixed. -/
theorem local_late_velocity_bound (φ : ℕ → H1) (realφ : ∀ n,star (h1ToL2 (φ n))=h1ToL2 (φ n))
    (p epoch x₀ r L : ℕ→ℝ) (a b : ℝ) (ab : a≤b) (B : ℝ) (bp : 0≤B)
    (lp : ∀ n,0<L n) (pos : ∀ n t,t∈Icc a b → 0<epoch n+(r n)^4*(L n*t)) :
    let U := fun n => finiteProtectedHLSlowVelocity (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    let H := fun n => finiteProtectedHLSlowHeight (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (-(1/2):ℝ) (1/2)))
    ∀ (F : ℝ→ℝ→ℝ) (w : Lp ℝ 4 μ) (g : ℕ→ℝ),
    (∀ t∈Icc a b,∀ x∈Icc (-(1/2):ℝ) (1/2),Tendsto (fun n => H n t x-g n) atTop (𝓝 (F t x))) →
    Tendsto (fun n => ∫ z,(U n z.1 z.2-w z)^4 ∂μ) atTop (𝓝 0) →
    (∀ t∈Icc (-1/4:ℝ) 0,∀ x∈Icc (-1/8:ℝ) (1/8),∀ y∈Icc (-1/8:ℝ) (1/8),|F t y-F t x|≤B*|y-x|) →
    ∀ᵐ z ∂μ,z.1∈Icc (-1/4:ℝ) 0 → z.2∈Ioo (-1/8:ℝ) (1/8) → |w z|≤B := by
  intro U H μ F w g hc conv lip
  let mt := volume.restrict (Ioc a b)
  let mx := volume.restrict (Ioc (-(1/2):ℝ) (1/2))
  let : IsFiniteMeasure mt := ⟨by simp [mt]⟩
  let : IsFiniteMeasure mx := ⟨by simp [mx]⟩
  let : IsFiniteMeasure μ := by change IsFiniteMeasure (mt.prod mx); infer_instance
  let J := Icc (-(1/2):ℝ) (1/2)
  have jj : (-(1/2):ℝ)≤1/2 := by norm_num
  have cu (n : ℕ) : ContinuousOn (Function.uncurry (U n)) (Icc a b ×ˢ J) := by
    simpa only [Function.uncurry_def,iteratedDeriv_zero] using finite_HL_joint_slow_jet (φ n) (realφ n) (p:=p n) (x₀:=x₀ n) (l:=(-(1/2):ℝ)) (h:=1/2) (pos n) 0 (by decide)
  have um (n : ℕ) : MemLp (Function.uncurry (U n)) 4 μ := local_rectangle_mem_fourth _ _ _ _ _ ab jj (cu n)
  let e := fun (n : ℕ) (z : ℝ×ℝ) => (U n z.1 z.2-w z)^4
  have ei (n : ℕ) : Integrable (e n) (mt.prod mx) := by
    have d := (um n).sub (Lp.memLp w)
    have h := MemLp.integrable_norm_pow (p:=4) d (by decide)
    simpa only [e,Pi.sub_apply,Function.uncurry_def,Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)] using h
  obtain ⟨s,sm,good⟩ := local_height_slice_convergence mt mx e (fun n z => by dsimp [e]; positivity) ei conv
  have w_int := (Lp.memLp w).integrable (by norm_num)
  have w_slice : ∀ᵐ t ∂mt,Integrable (fun x => w (t,x)) mx := w_int.prod_right_ae
  have e_slice := ae_all_iff.2 (fun n => (ei n).prod_right_ae)
  have times : ∀ᵐ t ∂mt,t∈Ioc a b := ae_restrict_mem measurableSet_Ioc
  apply (Measure.ae_prod_iff_ae_ae ?_).2
  · filter_upwards [good,w_slice,e_slice,times] with t gt wt et ht
    have ti := mem_Icc_of_Ioc ht
    have iw : IntervalIntegrable (fun x => w (t,x)) volume (-(1/2):ℝ) (1/2) := (intervalIntegrable_iff_integrableOn_Ioc_of_le jj).2 wt
    have iu (n : ℕ) : IntervalIntegrable (U n t) volume (-(1/2):ℝ) (1/2) := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le jj]
      have tr : Continuous (fun x : ℝ => (t,x)) := continuous_const.prodMk continuous_id
      simpa only [Function.comp_def,Function.uncurry_def] using (cu n).comp tr.continuousOn (show MapsTo (fun x : ℝ => (t,x)) J (Icc a b ×ˢ J) from fun x hx => ⟨ti,hx⟩)
    have prim := local_height_slice_primitive jj (fun n => H (s n) t) (fun n => U (s n) t) (F t) (fun x => w (t,x)) (g ∘ s)
      (fun x hx => (hc t ti x hx).comp sm.tendsto_atTop)
      (by intro n x hx; apply intervalIntegral.integral_eq_sub_of_hasDerivAt
          · exact fun y _ => hasDerivAt_finiteProtectedHLSlowHeight_space (φ (s n)) (realφ _) (lp _) (pos _ t ti) y
          · apply (iu (s n)).mono_set'
            rw [uIoc_of_le hx.1,uIoc_of_le jj]
            exact Ioc_subset_Ioc le_rfl hx.2)
      (fun n => iu (s n)) iw (fun n => (intervalIntegrable_iff_integrableOn_Ioc_of_le jj).2 (et (s n))) (by simpa only [intervalIntegral.integral_of_le jj,e,mx] using gt)
    have aeDer : ∀ᵐ x ∂mx, x∈uIcc (-(1/2):ℝ) (1/2) → ∀ c∈uIcc (-(1/2):ℝ) (1/2),HasDerivAt (fun y => ∫ v in c..y,w (t,v)) (w (t,x)) x := ae_restrict_of_ae iw.ae_hasDerivAt_integral
    filter_upwards [aeDer] with x dx
    intro late hx
    have inner : Ioo (-1/8:ℝ) (1/8) ⊆ J := Ioo_subset_Icc_self.trans (Icc_subset_Icc (by norm_num) (by norm_num))
    rw [uIcc_of_le jj] at dx
    have D := dx (inner hx) (-(1/2):ℝ) ⟨le_rfl,jj⟩
    rw [←Real.norm_eq_abs,←D.deriv]
    apply norm_deriv_le_of_lip' bp
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    simp only [Real.norm_eq_abs,prim x (inner hx),prim y (inner hy),sub_sub_sub_cancel_right]
    exact lip t late x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy)
  · change MeasurableSet {z : ℝ×ℝ | z.1∈Icc (-1/4:ℝ) 0 → z.2∈Ioo (-1/8:ℝ) (1/8) → |w z|≤B}
    measurability
end KS.Stability
