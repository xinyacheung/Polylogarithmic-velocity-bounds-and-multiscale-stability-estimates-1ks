import KS.Stability.Localization.SmoothBandKernel
open Set MeasureTheory Filter
open scoped ENNReal NNReal ContDiff Topology
namespace KS.Stability
/-- Uniform translation of one chosen band kernel across an interior
half-box. Its first four test slots agree on both physical walls. -/
theorem local_translated_kernel (k : ℝ → ℝ) (r : ℝ) (hr : 0<r) (small : 2*r<1/2)
    (ck : ContDiff ℝ 4 k) (supp : Function.support k⊆Ioo r (2*r)) :
    ∃ D : ℝ,0≤D ∧ ∀ c∈Icc (-(1/2):ℝ) (1/2),
      let J := fun i y => iteratedDeriv i k (y-c)
      (∀ i≤4,Continuous (J i)) ∧ (∀ i≤4,∀ y∈Icc (-1:ℝ) 1, |J i y|≤D) ∧
      (∀ i<4,∀ y : ℝ,HasDerivAt (J i) (J (i+1) y) y) ∧
      (∀ i<4,J i (-1)=0 ∧ J i 1=0) := by
  let S := Icc (-2:ℝ) 2
  have C (i : ℕ) (hi : i≤4) : Continuous (iteratedDeriv i k) := ck.continuous_iteratedDeriv i (by exact_mod_cast hi)
  obtain ⟨D,hD⟩ := isCompact_Icc.bddAbove_image (K:=S) (f:=fun x : ℝ => ∑ i ∈ Finset.range 5, |iteratedDeriv i k x|)
    (by apply continuousOn_finsetSum; intro i hi; exact ((C i (by have := Finset.mem_range.mp hi; omega)).abs).continuousOn)
  refine ⟨max 0 D,le_max_left ..,?_⟩
  intro c hc J
  have jac (y : ℝ) : HasDerivAt (fun z : ℝ => z-c) 1 y := (hasDerivAt_id y).sub_const c
  have wall (x : ℝ) (hx : x<r ∨ 2*r<x) (i : ℕ) : iteratedDeriv i k x=0 := by
    have outside : ∀ᶠ z in 𝓝 x,z<r ∨ 2*r<z := by
      rcases hx with h|h
      · exact (gt_mem_nhds h).mono (fun z hz => Or.inl hz)
      · exact (lt_mem_nhds h).mono (fun z hz => Or.inr hz)
    have zero : k=ᶠ[𝓝 x](fun _ => 0) := outside.mono fun z hz => by
      by_contra hn
      have inside := supp (show z∈Function.support k from hn)
      rcases hz with hh|hh <;> linarith only [hh,inside.1,inside.2]
    simpa using zero.iteratedDeriv_eq i
  refine ⟨fun i hi => (C i hi).comp (continuous_id.sub continuous_const),?_,?_,?_⟩
  · intro i hi y hy
    have mem : y-c∈S := ⟨by linarith only [hy.1,hc.2],by linarith only [hy.2,hc.1]⟩
    exact (Finset.single_le_sum (f:=fun j => |iteratedDeriv j k (y-c)|) (fun j _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))).trans ((hD ⟨y-c,mem,rfl⟩).trans (le_max_right ..))
  · intro i hi y
    have H := ((ck.differentiable_iteratedDeriv i (by exact_mod_cast hi) (y-c)).hasDerivAt).comp y (jac y)
    simpa only [J,iteratedDeriv_succ,mul_one,Function.comp_def] using H
  · intro i hi
    exact ⟨wall _ (Or.inl (by linarith only [hr,hc.1])) i,wall _ (Or.inr (by linarith only [small,hc.2])) i⟩
end KS.Stability
