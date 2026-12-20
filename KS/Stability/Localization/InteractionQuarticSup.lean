import KS.Stability.Localization.BandSupBound
open Set
namespace KS.Stability
/-- Fixed centers, with independent choices of representatives across
bands. All test functions have already been integrated in time. -/
theorem local_interaction_quartic_sup {α : Type*} (I : Finset ℤ) (D : ℤ→Set α) (ne : ∀ i,(D i).Nonempty)
    (Q W : ℤ→α→ℝ) {M : ℝ} (qp : ∀ i∈I,∀ x∈D i,0≤Q i x)
    (inner : ∀ i∈I,∀ x∈D i,Q i x≤16*W i x)
    (bounds : ∀ x : ℤ→α,(∀ i∈I,x i∈D i) → (∑ i∈I,(W i (x i))^2)≤M^2) :
    (∑ i∈I,sSup ((fun x => (Q i x)^2) '' D i))≤(16*M)^2 := by
  apply local_band_sup_bound I D _ _ ne
  intro x hx
  calc
    _≤∑ i∈I,256*(W i (x i))^2 := by
      apply Finset.sum_le_sum; intro i hi
      have R := pow_le_pow_left₀ (qp i hi _ (hx i hi)) (inner i hi _ (hx i hi)) 2
      nlinarith only [R]
    _≤_ := by rw [←Finset.mul_sum]; nlinarith only [bounds x hx]
/-- For nonnegative increments an upper bound on square-suprema also
yields the ordinary supremum per band inside the Euclidean norm. -/
theorem local_interaction_sup_square {α : Type*} {D : Set α} (ne : D.Nonempty) (q : α→ℝ)
    (nonneg : ∀ x∈D,0≤q x) (bd : BddAbove ((fun x => (q x)^2) '' D)) :
    (sSup (q '' D))^2=sSup ((fun x => (q x)^2) '' D) := by
  let S := sSup ((fun x => (q x)^2) '' D)
  let z := ne.choose
  have hz : z∈D := ne.choose_spec
  have sl (x : α) (hx : x∈D) : (q x)^2≤S := le_csSup bd ⟨x,hx,rfl⟩
  have sp := (sq_nonneg _).trans (sl z hz)
  have lim (x : α) (hx : x∈D) : q x≤Real.sqrt S := by
    have H := Real.sqrt_le_sqrt (sl x hx)
    rwa [Real.sqrt_sq (nonneg x hx)] at H
  have B : BddAbove (q '' D) := ⟨_,fun x hx => by obtain ⟨x,hx,rfl⟩ := hx; exact lim x hx⟩
  have q0 := (nonneg z hz).trans (le_csSup B ⟨z,hz,rfl⟩)
  have qle : sSup (q '' D)≤Real.sqrt S := csSup_le (ne.image _) (fun x hx => by obtain ⟨x,hx,rfl⟩ := hx; exact lim x hx)
  apply le_antisymm
  · have H := pow_le_pow_left₀ q0 qle 2
    rwa [Real.sq_sqrt sp] at H
  · apply csSup_le (ne.image _)
    rintro _ ⟨x,hx,rfl⟩
    exact pow_le_pow_left₀ (nonneg x hx) (le_csSup B ⟨x,hx,rfl⟩) 2
end KS.Stability