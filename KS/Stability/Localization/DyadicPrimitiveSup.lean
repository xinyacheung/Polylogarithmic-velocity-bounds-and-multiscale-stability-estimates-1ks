import KS.Stability.Localization.BandSupBound
import KS.Stability.Localization.DyadicIntervalIncrements
open Set MeasureTheory
open scoped BigOperators
namespace KS.Stability
/-- Uniform local dyadic square sum with independently chosen centers and
lengths at every nonempty scale, normalized by the true length. -/
theorem local_dyadic_primitive_sup (Ω : Set ℝ) (hΩ : MeasurableSet Ω)
    (u : ℝ → ℝ) (hu : MemLp (Ω.indicator u) 2 volume) (s : Finset ℤ)
    (D : ℤ → Set (ℝ × ℝ)) (base A : ℝ) (hl : 1<base) (hA : 0≤A)
    (hne : ∀ i∈s,(D i).Nonempty)
    (hw : ∀ i∈s,∀ z∈D i,(base^i)^2≤z.2 ∧ z.2≤A*(base^i)^2 ∧ Ioc z.1 (z.1+z.2)⊆Ω) :
    let q := base⁻¹
    let F := fun (z : ℝ × ℝ) => ((∫ t in z.1..z.1+z.2,u t)/Real.sqrt z.2)^2
    ∑ i∈s,sSup (F '' D i)≤(A*((1-q)⁻¹+(1-q)⁻¹*q))*‖hu.toLp (Ω.indicator u)‖^2 := by
  classical
  intro q F
  let D' := fun i => if i∈s then D i else {((0:ℝ),0)}
  have NN (i : ℤ) : (D' i).Nonempty := by
    by_cases h : i∈s
    · simpa only [D',ite_eq_left h] using hne i h
    · simp [D',h]
  have sumEq : (∑ i∈s,sSup (F '' D i))=∑ i∈s,sSup (F '' D' i) := by
    apply Finset.sum_congr rfl; intro i hi; simp only [D',ite_eq_left hi]
  rw [sumEq]
  apply local_band_sup_bound s D' (fun _ => F) _ NN
  intro f inside
  let d := fun i => if i∈s then (f i).2 else 0
  let x := fun i => (f i).1
  have inD (i) (hi : i∈s) : f i∈D i := by simpa only [D',ite_eq_left hi] using inside i hi
  have H (i) (hi : i∈s) := hw i hi _ (inD i hi)
  have size (i) : 0≤d i ∧ d i≤A*(base^i)^2 := by
    by_cases hi : i∈s
    · simpa only [d,ite_eq_left hi] using And.intro ((sq_nonneg _).trans (H i hi).1) (H i hi).2.1
    · simp only [d,ite_eq_right hi]; exact ⟨le_rfl,mul_nonneg hA (sq_nonneg _)⟩
  have cmp := local_dyadic_interval_increments Ω hΩ u hu s x d base A hl hA
    (fun i => (size i).1) (fun i => (size i).2) (fun i hi => by simpa only [x,d,ite_eq_left hi] using (H i hi).2.2)
  apply le_trans (Finset.sum_le_sum ?_) cmp
  intro i hi
  dsimp only [F,x,d]; rw [ite_eq_left hi]
  have w : 0<base^i := zpow_pos (zero_lt_one.trans hl) i
  have bd := (Real.le_sqrt w.le (show 0≤(f i).2 from (sq_nonneg _).trans (H i hi).1)).mpr (H i hi).1
  rw [div_pow,div_pow]; apply div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos w) (pow_le_pow_left₀ w.le bd 2)
end KS.Stability
