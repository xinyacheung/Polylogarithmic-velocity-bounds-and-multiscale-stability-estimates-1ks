import KS.Stability.PhysicalSpace.SlopePDE
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
open Set Filter MeasureTheory SchwartzMap
open scoped Topology
namespace KS.Stability

/-- At each time at which the minimized actual relative energy is
differentiable, its derivative is computed by freezing a minimizing
phase. The velocity time derivative is the true KS equation. -/
theorem actual_deep_wing_frozen_phase_time {ι : Type*} (φ : H1)
    (realφ : star (h1ToL2 φ)=h1ToL2 φ) {a b c d t : ℝ} (ap : 0<a)
    (cd : c≤d) (ht : t∈Ioo a b)
    (ζ ζt : ℝ → ℝ → ℝ) (S St : ι → ℝ → ℝ → ℝ) (i : ι)
    (dz : ∀ τ∈Ioo a b,∀ x∈Icc c d,HasDerivAt (fun s => ζ s x) (ζt τ x) τ)
    (ds : ∀ τ∈Ioo a b,∀ x∈Icc c d,HasDerivAt (fun s => S i s x) (St i τ x) τ) :
    let U := physicalKSHeightSlope φ realφ
    let V := fun τ x => U τ x-S i τ x
    let F := fun τ x => ζ τ x*(V τ x)^2/2
    let jet := fun τ x => -(iteratedDeriv 4 (U τ) x)-iteratedDeriv 2 (U τ) x-U τ x*deriv (U τ) x
    let G := fun τ x => ζt τ x*(V τ x)^2/2+ζ τ x*V τ x*(jet τ x-St i τ x)
    let E := fun τ => sInf (range (fun q => ∫ x in c..d,ζ τ x*(U τ x-S q τ x)^2/2))
    ContinuousOn (Function.uncurry F) (Ioo a b ×ˢ Icc c d) →
    ContinuousOn (Function.uncurry G) (Ioo a b ×ˢ Icc c d) →
    (∀ τ∈Ioo a b,BddBelow (range (fun q => ∫ x in c..d,ζ τ x*(U τ x-S q τ x)^2/2))) →
    E t=(∫ x in c..d,F t x) →
    ∀ D,HasDerivAt E D t → D=∫ x in c..d,G t x := by
  intro U V F jet G E cF cG below touch D dE
  let a' := (a+t)/2
  let b' := (t+b)/2
  have lu : Icc a' b'⊆Ioo a b := by
    intro τ hτ
    have low := hτ.1
    have high := hτ.2
    dsimp only [a',b'] at low high
    exact ⟨by linarith only [low,ht.1],by linarith only [high,ht.2]⟩
  have td : t∈Ioo a' b' := ⟨by dsimp only [a']; linarith only [ht.1],by dsimp only [b']; linarith only [ht.2]⟩
  have hc : Icc a' b' ×ˢ Icc c d⊆Ioo a b ×ˢ Icc c d := Set.prod_mono lu (Subset.refl _)
  obtain ⟨K,bound⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (cG.mono hc)
  have fI (τ : ℝ) (hτ : τ∈Ioo a b) : IntervalIntegrable (F τ) volume c d :=
    (cF.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨hτ,hx⟩)).intervalIntegrable_of_Icc cd
  have gI : IntervalIntegrable (G t) volume c d :=
    (cG.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨ht,hx⟩)).intervalIntegrable_of_Icc cd
  have df (τ x : ℝ) (hτ : τ∈Ioo a b) (hx : x∈Icc c d) :
      HasDerivAt (fun s => F s x) (G τ x) τ := by
    have d := (hasDerivAt_physicalKSHeightSlope_PDE φ realφ (ap.trans hτ.1) x).fun_sub (ds τ hτ x hx)
    have h := ((dz τ hτ x hx).fun_mul (d.fun_pow 2)).div_const 2
    convert h using 1
    dsimp only [G,V,jet,U]
    ring
  have hd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ:=volume) (a:=c) (b:=d) (F:=F) (F':=G) (x₀:=t) (s:=Ioo a' b') (bound:=fun _ => K)
      (Ioo_mem_nhds td.1 td.2)
      (by filter_upwards [Ioo_mem_nhds td.1 td.2] with τ hτ
          exact (intervalIntegrable_iff.mp (fI τ (lu (Ioo_subset_Icc_self hτ)))).aestronglyMeasurable)
      (fI t ht) (intervalIntegrable_iff.mp gI).aestronglyMeasurable
      (Eventually.of_forall fun x hx τ hτ => bound (τ,x) ⟨Ioo_subset_Icc_self hτ,
        by simpa only [uIcc_of_le cd] using uIoc_subset_uIcc hx⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun x hx τ hτ => df τ x (lu (Ioo_subset_Icc_self hτ))
        (by simpa only [uIcc_of_le cd] using uIoc_subset_uIcc hx))).2
  have hi : IsLocalMin (fun τ => (∫ x in c..d,F τ x)-E τ) t := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
    rw [touch,sub_self]
    have cmp : E τ≤∫ x in c..d,F τ x := csInf_le (below τ hτ) ⟨i,rfl⟩
    exact sub_nonneg.mpr cmp
  have h := hi.hasDerivAt_eq_zero (hd.fun_sub dE)
  linarith

end KS.Stability
