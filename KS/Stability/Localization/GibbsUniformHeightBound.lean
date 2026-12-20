import KS.Stability.Localization.HeightAscoli
import KS.Stability.Localization.PhysicalSmoothHeightContinuity
open Set Filter MeasureTheory SchwartzMap
open scoped BoundedContinuousFunction Topology
namespace KS.Stability
/-- Uniform height convergence bounds every normalized true potential,
including the finitely many early indices before any scale estimate. -/
theorem local_gibbs_uniform_height_bound (φ : ℕ→H1) (realφ : ∀ n,star (h1ToL2 (φ n))=h1ToL2 (φ n))
    (p epoch x₀ r L : ℕ→ℝ) (a b : ℝ) (pos : ∀ n t,t∈Icc a b → 0<epoch n+(r n)^4*(L n*t)) :
    let H := fun n => finiteProtectedHLSlowHeight (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    let Z := Icc a b × Icc (-(1/2):ℝ) (1/2)
    ∀ (F : Z →ᵇ ℝ),TendstoUniformly (fun n (z:Z) => H n z.1.val z.2.val-H n a 0) F atTop →
    ∃ O : ℝ,0≤O ∧ ∀ n,∀ z∈Icc a b ×ˢ Icc (-(1/2):ℝ) (1/2),|H n z.1 z.2-H n a 0|≤O := by
  intro H Z F hc
  let R := Icc a b ×ˢ Icc (-(1/2):ℝ) (1/2)
  have he (n : ℕ) : ContinuousOn (Function.uncurry (H n)) R := by
    let τ := fun z : ℝ×ℝ => epoch n+(r n)^4*(L n*z.1)
    let x := fun z : ℝ×ℝ => x₀ n+r n*(L n*z.2)
    let f := fun z : ℝ×ℝ => (τ z,x z+p n*(τ z-epoch n))
    have ct : Continuous τ := by dsimp [τ]; fun_prop
    have cx : Continuous x := by dsimp [x]; fun_prop
    have cf : Continuous f := ct.prodMk (cx.add (continuous_const.mul (ct.sub continuous_const)))
    have cj := continuousOn_iteratedDeriv_globalHeightRepresentativeTime_joint (φ n) (realφ n) 0 (by decide)
    simp only [iteratedDeriv_zero] at cj
    have cm : MapsTo f R (Ioi (0:ℝ) ×ˢ (univ : Set ℝ)) := fun z hz => ⟨pos n z.1 hz.1,mem_univ _⟩
    have V := Complex.continuous_re.comp_continuousOn (cj.comp cf.continuousOn cm)
    exact continuousOn_const.mul (((continuousOn_const.mul V).sub (continuousOn_const.mul cx.continuousOn)).sub
      ((continuousOn_const.mul (ct.continuousOn.sub continuousOn_const)).div_const 2))
  have each (n : ℕ) : ∃ K : ℝ,0≤K ∧ ∀ z∈R,|H n z.1 z.2-H n a 0|≤K := by
    have C := ((he n).sub (continuousOn_const (c:=H n a 0))).abs
    obtain ⟨k,hk⟩ := (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn C |>.bddAbove
    exact ⟨max 0 k,le_max_left ..,fun z hz => (hk ⟨z,hz,rfl⟩).trans (le_max_right ..)⟩
  choose K kp bound using each
  obtain ⟨N,tail⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.mp hc 1 zero_lt_one)
  let early := ∑ i∈Finset.range N,K i
  have ep : 0≤early := Finset.sum_nonneg (fun i _ => kp i)
  refine ⟨early+‖F‖+1,by positivity,?_⟩
  intro n z hz
  by_cases hn : N≤n
  · let z' : Z := (⟨z.1,hz.1⟩,⟨z.2,hz.2⟩)
    have D := tail n hn z'
    change |F z'-(H n z.1 z.2-H n a 0)|<1 at D
    have fb := F.norm_coe_le_norm z'
    rw [Real.norm_eq_abs] at fb
    exact (abs_le.mpr ⟨by linarith only [(abs_lt.mp D).2,(abs_le.mp fb).1,ep],by linarith only [(abs_lt.mp D).1,(abs_le.mp fb).2,ep]⟩)
  · have le : K n≤early := Finset.single_le_sum (fun i _ => kp i) (Finset.mem_range.mpr (lt_of_not_ge hn))
    linarith only [bound n z hz,le,norm_nonneg F]
end KS.Stability
