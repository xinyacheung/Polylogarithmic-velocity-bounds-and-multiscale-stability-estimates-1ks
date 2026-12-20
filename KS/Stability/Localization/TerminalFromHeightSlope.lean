import KS.Stability.Localization.LateVelocityBound
import KS.Stability.Localization.FourthClippedSubbox
import KS.Stability.Localization.TerminalFromLateLimit
open Set MeasureTheory SchwartzMap Filter
open scoped ENNReal NNReal Topology
namespace KS.Stability
set_option maxHeartbeats 1600000
/-- The spatial Lipschitz bound on the joint height limit controls the
true terminal mass about the same center, with all constants fixed before
the physical sequence and no assumption on a terminal trace of the limit. -/
theorem local_terminal_from_height_slope :
    ∃ C : ℝ,1≤C ∧ ∀ (B l a b : ℝ),0≤B → 0<l → l<1/8 → a≤ -l → 0≤b →
    ∀ (φ : ℕ→H1) (realφ : ∀ n,star (h1ToL2 (φ n))=h1ToL2 (φ n))
      (p epoch x₀ r L : ℕ→ℝ), (∀ n,0<L n) →
    (∀ n t,t∈Icc a b → 0<epoch n+(r n)^4*(L n*t)) →
    (∀ᶠ n in atTop,1≤l*L n ∧ ((r n)^2/(l*L n))^2≤4*((l*L n)^3)⁻¹) →
    let U := fun n => finiteProtectedHLSlowVelocity (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    let H := fun n => finiteProtectedHLSlowHeight (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (-(1/2):ℝ) (1/2)))
    ∀ (F : ℝ→ℝ→ℝ) (w : Lp ℝ 4 μ) (g : ℕ→ℝ),
    (∀ t∈Icc a b,∀ x∈Icc (-(1/2):ℝ) (1/2),Tendsto (fun n => H n t x-g n) atTop (𝓝 (F t x))) →
    Tendsto (fun n => ∫ z,(U n z.1 z.2-w z)^4 ∂μ) atTop (𝓝 0) →
    (∀ t∈Icc (-1/4:ℝ) 0,∀ x∈Icc (-1/8:ℝ) (1/8),∀ y∈Icc (-1/8:ℝ) (1/8),|F t y-F t x|≤B*|y-x|) →
    ∀ᶠ n in atTop,(∫ x in -l/2..l/2,(U n 0 x)^2)≤C*(1+B^4)*l := by
  obtain ⟨C,c1,rule⟩ := local_terminal_from_late_limit
  refine ⟨C,c1,?_⟩
  intro B l a b bp lp small left right φ realφ p epoch x₀ r L hL pos fees U H μ F w g hc conv lip
  have ab : a≤b := by linarith
  have jj : (-(1/2):ℝ)≤1/2 := by norm_num
  have aeBound := local_late_velocity_bound φ realφ p epoch x₀ r L a b ab B bp hL pos F w g hc conv lip
  have cu (n : ℕ) : ContinuousOn (Function.uncurry (U n)) (Icc a b ×ˢ Icc (-(1/2):ℝ) (1/2)) := by
    simpa only [Function.uncurry_def,iteratedDeriv_zero] using finite_HL_joint_slow_jet (φ n) (realφ n) (p:=p n) (x₀:=x₀ n) (l:=(-(1/2):ℝ)) (h:=1/2) (pos n) 0 (by decide)
  obtain ⟨v,vm,vb,vcon⟩ := local_fourth_clipped_subbox bp lp small left right U w
    (fun n => local_rectangle_mem_fourth _ _ _ _ _ ab jj (cu n)) aeBound conv
  let μ₀ := (volume.restrict (Ioc (-1:ℝ) 0)).prod (volume.restrict (Ioc (-1:ℝ) 1))
  let T := fun z : ℝ×ℝ => (l*z.1,l*z.2)
  have tc : Continuous T := (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
  have Tin (z : ℝ×ℝ) (hz : z∈Icc (-1:ℝ) 0 ×ˢ Icc (-1:ℝ) 1) : T z∈Icc a b ×ˢ Icc (-(1/2):ℝ) (1/2) := by
    obtain ⟨⟨t₁,t₂⟩,⟨x₁,x₂⟩⟩ := hz
    exact ⟨⟨by dsimp [T]; nlinarith only [left,mul_nonneg lp.le (show 0≤z.1+1 by linarith)],
      by dsimp [T]; nlinarith only [right,mul_nonpos_of_nonneg_of_nonpos lp.le t₂]⟩,
      ⟨by dsimp [T]; nlinarith only [small,mul_nonneg lp.le (show 0≤z.2+1 by linarith)],
      by dsimp [T]; nlinarith only [small,mul_nonneg lp.le (show 0≤1-z.2 by linarith)]⟩⟩
  let : IsFiniteMeasure μ₀ := by dsimp [μ₀]; infer_instance
  have vm' : MemLp (v ∘ T) 4 μ₀ := MemLp.of_bound (vm.comp tc.measurable).aestronglyMeasurable B
    (Eventually.of_forall (fun z => vb (T z)))
  have scaled (n : ℕ) : MemLp (Function.uncurry (fun t x : ℝ => U n (l*t) (l*x))) 4 μ₀ :=
    local_rectangle_mem_fourth _ _ _ _ _ (by norm_num) (by norm_num) (by simpa only [Function.comp_def,Function.uncurry_def,T] using (cu n).comp tc.continuousOn Tin)
  have scaledError (n : ℕ) := MemLp.integrable_norm_pow (p:=4) ((scaled n).sub vm') (by decide)
  have positive (n : ℕ) (s : ℝ) (hs : s∈Icc (-1:ℝ) 0) : 0<epoch n+(r n)^4*((l*L n)*s) := by
    have mem := (Tin (s,0) ⟨hs,by constructor <;> norm_num⟩).1
    convert pos n (l*s) mem using 1; ring
  have applied := rule B l bp lp φ realφ p epoch x₀ r L (fun _ => 0) (fun _ t x => v (t,x))
    (fees.mono (fun n hn => ⟨hn.1,positive n,hn.2⟩))
    (fun _ => Eventually.of_forall (fun z => vb (T z))) (by
      intro n
      simpa only [zero_add,Pi.sub_apply,Function.uncurry_def,Function.comp_def,Real.norm_eq_abs,T] using scaledError n)
    (by simpa only [zero_add] using vcon)
  simpa only [zero_sub,zero_add,neg_div] using applied
end KS.Stability
