import KS.Stability.Ritz.IndicatorBasis
import KS.Stability.Ritz.UpperCellEntry
import KS.Stability.Ritz.DiagonalCellEntry
open Set MeasureTheory Filter
namespace KS.Stability
private theorem kernel_swap (T0 T1:ℝ→ℝ) (s t:ℝ) : shockRitzKernel T0 T1 s t=shockRitzKernel T0 T1 t s:=by
  rcases lt_trichotomy s t with H|H|H
  · simp [shockRitzKernel,H.le,not_le.mpr H]
  · rw [H]
  · simp [shockRitzKernel,H.le,not_le.mpr H]
/-- All three script channels and the normalized free row read on their
actual basis functions, including both unequal-cell orderings. -/
theorem shock_ritz_script_entries (T0 T1 b:ℝ→ℝ) (t0:Continuous T0) (t1:Continuous T1)
    {h:ℝ} (hp:0<h) (i j:ℕ) :
    let a:=fun k:ℕ=>(k:ℝ)*h
    let χ:=fun k:ℕ=>shockRitzBasis (a k) h
    let X:=fun k:ℕ=>∫ u in (0:ℝ)..h,T0 (a k+u)+u*T1 (a k+u)
    let Y:=fun k:ℕ=>∫ u in (0:ℝ)..h,T1 (a k+u)
    let Z:=fun k:ℕ=>(2/h)*(∫ u in (0:ℝ)..h,u*T0 (a k+u))+(1/h)*(∫ u in (0:ℝ)..h,u^2*T1 (a k+u))
    let off:=fun l r:ℕ=>X r+(a r-(a l+h/2))*Y r
    let μ:=ritzHalfMeasure
    (∫ z:ℝ×ℝ,shockRitzKernel T0 T1 z.1 z.2*χ i z.1*χ j z.2 ∂μ.prod μ)=
      (if i < j then off i j else if j < i then off j i else Z i) ∧
    (∫ s,b s*χ i s ∂μ)=(∫ u in (0:ℝ)..h,b (a i+u))/Real.sqrt h:=by
  intro a χ X Y Z off μ
  have ap (k:ℕ) : 0≤a k:=by dsimp only [a];positivity
  let K:=fun z:ℝ×ℝ=>shockRitzKernel T0 T1 z.1 z.2
  obtain ⟨entry,row⟩:=shock_ritz_indicator_basis (ap i) (ap j) hp K b
  refine ⟨entry.trans ?_,row⟩
  have step (l r:ℕ) (H:l<r):a l+h≤a r:=by
    have H':((l:ℝ)+1)≤(r:ℝ):=by exact_mod_cast H
    exact (by dsimp only [a];simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right H' hp.le)
  rcases lt_trichotomy i j with ij|ij|ji
  · rw [ite_eq_left ij];exact shock_ritz_upper_cell_entry T0 T1 t0 t1 hp (step i j ij)
  · subst j;simp only [lt_irrefl,ite_false]
    exact shock_ritz_diagonal_cell_entry T0 T1 t0 t1 hp
  · rw [ite_eq_right (not_lt.mpr ji.le),ite_eq_left ji]
    have sym : (fun z:ℝ×ℝ=>K z.swap)=K:=by funext z;apply kernel_swap
    have swap:=integral_prod_swap (μ:=shockRitzCellMeasure (a j) h) (ν:=shockRitzCellMeasure (a i) h) K
    rw [sym] at swap
    rw [swap]
    exact shock_ritz_upper_cell_entry T0 T1 t0 t1 hp (step j i ji)
end KS.Stability
