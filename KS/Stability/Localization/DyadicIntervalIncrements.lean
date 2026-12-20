import KS.Stability.Localization.DyadicGramBessel
import KS.Stability.Localization.DyadicWindowRows
open Set MeasureTheory
open scoped BigOperators
namespace KS.Stability
/-- Each length and center is selected independently within its true dyadic
band. Only the L² norm on the common containing set enters the price. -/
theorem local_dyadic_interval_increments (Ω : Set ℝ) (_hΩ : MeasurableSet Ω)
    (u : ℝ → ℝ) (hu : MemLp (Ω.indicator u) 2 volume) (s : Finset ℤ)
    (x d : ℤ → ℝ) (base A : ℝ) (hl : 1<base) (hA : 0≤A)
    (hd : ∀ i,0≤d i) (hi : ∀ i,d i≤A*(base^i)^2)
    (inside : ∀ i∈s, Ioc (x i) (x i+d i)⊆Ω) :
    let q := base⁻¹
    ∑ i∈s,((∫ z in x i..x i+d i,u z)/(base^i))^2 ≤
      (A*((1-q)⁻¹+(1-q)⁻¹*q))*‖hu.toLp (Ω.indicator u)‖^2 := by
  intro q
  let I := fun i => Ioc (x i) (x i+d i)
  have hm (i : ℤ) : MeasurableSet (I i) := measurableSet_Ioc
  have hf (i : ℤ) : volume (I i)≠⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have width i : volume.real (I i)≤A*(base^i)^2 := by
    rw [Real.volume_real_Ioc_of_le (le_add_of_nonneg_right (hd i)),add_sub_cancel_left]; exact hi i
  let f := hu.toLp (Ω.indicator u)
  let g := fun i : ℤ => (base^i)⁻¹ • (indicatorConstLp 2 (hm i) (hf i) (1:ℝ) : Lp ℝ 2 volume)
  have row := local_dyadic_window_rows base A hl hA I hm hf width
  have lp : 0<base := zero_lt_one.trans hl
  have qp : 0≤q := inv_nonneg.mpr lp.le
  have q₁ : q<1 := (inv_lt_one₀ lp).mpr hl
  have C : 0≤A*((1-q)⁻¹+(1-q)⁻¹*q) := by have p := sub_pos.mpr q₁; positivity
  have H := local_dyadic_gram_bessel s f g _ C (fun i _ => row i s)
  apply le_trans (le_of_eq ?_) H
  refine Finset.sum_congr rfl fun i hs => ?_
  congr 1
  dsimp only [g]; rw [real_inner_smul_left,MeasureTheory.L2.inner_indicatorConstLp_one,
    intervalIntegral.integral_of_le (le_add_of_nonneg_right (hd i))]
  have eq : (∫ z in I i,f z)=(∫ z in I i,u z) := by
    apply setIntegral_congr_ae (hm i)
    filter_upwards [hu.coeFn_toLp] with z hz
    intro inI
    rw [show f z=Ω.indicator u z from hz,Set.indicator_of_mem (inside i hs inI)]
  rw [eq]; ring
end KS.Stability


