import KS.Stability.FiniteIntervals.ProtectedHLClosed
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology

namespace KS.Stability

/-- Primitive of the two integrable endpoint singularities. -/
noncomputable def finiteProtectedHLBarrier (a b A B t : ℝ) : ℝ :=
  2*A*(Real.sqrt (t-a)+Real.sqrt (b-a)-Real.sqrt (b-t))+(A+B)*(t-a)

theorem finiteProtectedHLBarrier_initial (a b A B : ℝ) :
    finiteProtectedHLBarrier a b A B a=0 := by
  simp [finiteProtectedHLBarrier]

theorem finiteProtectedHLBarrier_terminal (a b A B : ℝ) :
    finiteProtectedHLBarrier a b A B b=
      4*A*Real.sqrt (b-a)+(A+B)*(b-a) := by
  simp only [finiteProtectedHLBarrier,sub_self,Real.sqrt_zero,sub_zero]
  ring

theorem finiteProtectedHLBarrier_continuous (a b A B : ℝ) :
    Continuous (finiteProtectedHLBarrier a b A B) := by
  unfold finiteProtectedHLBarrier
  fun_prop

theorem finiteProtectedHLBarrier_hasDerivAt {a b A B t : ℝ}
    (ht : t∈Ioo a b) :
    HasDerivAt (finiteProtectedHLBarrier a b A B)
      (A/Real.sqrt (t-a)+A/Real.sqrt (b-t)+A+B) t := by
  have hl := ((hasDerivAt_id t).sub_const a).sqrt (sub_pos.mpr ht.1).ne'
  have hr := ((hasDerivAt_const t b).sub (hasDerivAt_id t)).sqrt (sub_pos.mpr ht.2).ne'
  have hh := (((hl.add_const (Real.sqrt (b-a))).sub hr).const_mul (2*A)).add
    (((hasDerivAt_id t).sub_const a).const_mul (A+B))
  convert hh using 1
  · funext s
    simp only [finiteProtectedHLBarrier,Pi.add_apply,Pi.sub_apply,id_eq]
  · simp only [Pi.sub_apply,id_eq]
    ring

/-- A Lipschitz deficit cannot place the perturbed minimum at the true
terminal endpoint. The competitor lies inside the same time interval. -/
theorem finiteProtectedHLBarrier_terminal_descent {n : ℝ → ℝ}
    {a b A B K : ℝ} (hab : a<b) (hA : 0<A) (hB : 0≤B) (hK : 0≤K)
    (hn : ∀ s∈Icc a b, |n s-n b|≤K*|s-b|) :
    ∃ s∈Ioo a b,
      n s+finiteProtectedHLBarrier a b A B s <
        n b+finiteProtectedHLBarrier a b A B b := by
  let d := min (Real.sqrt (b-a)/2) (A/(K+1))
  have hL : 0<b-a := sub_pos.mpr hab
  have hsqrt : 0<Real.sqrt (b-a) := Real.sqrt_pos.2 hL
  have hd : 0<d := lt_min (by positivity) (by positivity)
  have hd₁ : d≤Real.sqrt (b-a)/2 := min_le_left _ _
  have hd₂ : d≤A/(K+1) := min_le_right _ _
  have hdsmall : d^2<b-a := by
    have hsq := Real.sq_sqrt hL.le
    nlinarith only [hd,hd₁,hsqrt,hsq]
  have hKd : K*d≤A := by
    have ht := (le_div_iff₀ (by positivity : 0<K+1)).mp hd₂
    nlinarith only [ht,hd]
  let s := b-d^2
  have hs : s∈Ioo a b := by dsimp [s]; constructor <;> nlinarith only [hdsmall,sq_pos_of_pos hd]
  have hn' := (le_abs_self (n s-n b)).trans (hn s ⟨hs.1.le,hs.2.le⟩)
  have hdist : |s-b|=d^2 := by
    dsimp [s]
    rw [show b-d^2-b= -(d^2) by ring,abs_neg,abs_of_nonneg (sq_nonneg d)]
  rw [hdist] at hn'
  have hroot : Real.sqrt (b-s)=d := by
    dsimp [s]
    rw [show b-(b-d^2)=d^2 by ring,Real.sqrt_sq hd.le]
  have hmono : Real.sqrt (s-a)≤Real.sqrt (b-a) :=
    Real.sqrt_le_sqrt (sub_le_sub_right hs.2.le a)
  have hdrop : 2*A*d≤finiteProtectedHLBarrier a b A B b-
      finiteProtectedHLBarrier a b A B s := by
    rw [finiteProtectedHLBarrier_terminal]
    unfold finiteProtectedHLBarrier
    rw [hroot]
    have hp := mul_nonneg (show 0≤A+B by linarith) (sub_nonneg.mpr hs.2.le)
    nlinarith only [mul_le_mul_of_nonneg_left hmono (show 0≤2*A by positivity),hp]
  refine ⟨s,hs,?_⟩
  have hp := mul_le_mul_of_nonneg_right hKd hd.le
  have hpos := mul_pos hA hd
  nlinarith only [hn',hdrop,hp,hpos]

/-- A negative true terminal error beyond the explicit integral budget
produces an interior time minimum; neither endpoint is asserted to solve
the HJ contact equation. -/
theorem finiteProtectedHLBarrier_interior_minimum {n : ℝ → ℝ}
    {a b A B K : ℝ} (hab : a<b) (hA : 0<A) (hB : 0≤B) (hK : 0≤K)
    (hc : ContinuousOn n (Icc a b)) (hn₀ : n a=0)
    (hn : ∀ s∈Icc a b, |n s-n b|≤K*|s-b|)
    (hbad : n b+4*A*Real.sqrt (b-a)+(A+B)*(b-a)<0) :
    ∃ t∈Ioo a b, IsMinOn (fun s => n s+finiteProtectedHLBarrier a b A B s)
      (Icc a b) t := by
  let f := fun s => n s+finiteProtectedHLBarrier a b A B s
  have hf : ContinuousOn f (Icc a b) :=
    hc.add (finiteProtectedHLBarrier_continuous a b A B).continuousOn
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn ⟨a,le_rfl,hab.le⟩ hf
  have hfa : f a=0 := by simp only [f,hn₀,finiteProtectedHLBarrier_initial,add_zero]
  have hfb : f b<0 := by
    dsimp [f]
    rw [finiteProtectedHLBarrier_terminal]
    linarith only [hbad]
  have hta : a<t := by
    by_contra h
    have he : t=a := le_antisymm (not_lt.mp h) ht.1
    have hh := hm ⟨hab.le,le_rfl⟩
    rw [he,hfa] at hh
    exact (not_le_of_gt hfb) hh
  have htb : t<b := by
    by_contra h
    have he : t=b := le_antisymm ht.2 (not_lt.mp h)
    obtain ⟨s,hs,hd⟩ := finiteProtectedHLBarrier_terminal_descent hab hA hB hK hn
    have hh := hm ⟨hs.1.le,hs.2.le⟩
    rw [he] at hh
    exact (not_le_of_gt hd) hh
  exact ⟨t,⟨hta,htb⟩,hm⟩


end KS.Stability
