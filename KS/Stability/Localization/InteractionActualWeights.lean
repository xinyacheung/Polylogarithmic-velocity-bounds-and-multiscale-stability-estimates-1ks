import KS.Stability.Localization.DyadicMassAndBending
open Set MeasureTheory
namespace KS.Stability
/-- Fixed-band weights dominating every point in the true test interval.
Their centers of maximum may vary independently between the primitive
and slope. The payment uses actual mass and bending on radius 6B. -/
theorem local_interaction_actual_weights :
    ∃ C : ℝ, 0≤C ∧ ∀ (u F : ℝ→ℝ),ContDiff ℝ 2 u → (∀ x,HasDerivAt F (u x) x) →
    ∀ (c B : ℝ),0<B → ∀ (s : Finset ℤ) (ℓ : ℤ→ℝ),
    (∀ i∈s,((Real.sqrt 2)^i)^2≤ℓ i ∧ ℓ i≤2*((Real.sqrt 2)^i)^2 ∧ 0<ℓ i ∧ ℓ i≤B) →
    let m := ∫ x in c-6*B..c+6*B,(u x)^2
    let d := ∫ x in c-6*B..c+6*B,(deriv (deriv u) x)^2
    ∃ P G : ℤ→ℝ,(∀ i∈s,0≤P i ∧ 0≤G i ∧ ∀ x∈Icc (c-B) (c+B),
      |F (x+ℓ i)-F x|/Real.sqrt (ℓ i)≤P i ∧ |u (x+ℓ i)-u x|/Real.sqrt (ℓ i)≤G i) ∧
      (∑ i∈s,(P i)^2)≤C*m ∧ (∑ i∈s,(G i)^2)≤C*(Real.sqrt m*Real.sqrt d+m/(2*B)^2) := by
  obtain ⟨C,c0,S⟩ := local_dyadic_mass_and_bending
  refine ⟨C,c0,?_⟩
  intro u F su dF c B bp s ℓ band m d
  let I := Icc (c-B) (c+B)
  have ne : I.Nonempty := ⟨c,by dsimp [I]; constructor <;> linarith⟩
  let A := fun i x => |F (x+ℓ i)-F x|/Real.sqrt (ℓ i)
  let V := fun i x => |u (x+ℓ i)-u x|/Real.sqrt (ℓ i)
  have cF : Continuous F := continuous_iff_continuousAt.mpr (fun x => (dF x).continuousAt)
  have ca (i : ℤ) : Continuous (A i) := ((cF.comp (continuous_id.add continuous_const)).sub cF).abs.div_const _
  have cv (i : ℤ) : Continuous (V i) := ((su.continuous.comp (continuous_id.add continuous_const)).sub su.continuous).abs.div_const _
  choose x hx xmax using (fun i : ℤ => isCompact_Icc.exists_isMaxOn ne (ca i).continuousOn)
  choose y hy ymax using (fun i : ℤ => isCompact_Icc.exists_isMaxOn ne (cv i).continuousOn)
  let P := fun i => A i (x i)
  let G := fun i => V i (y i)
  refine ⟨P,G,?_,?_⟩
  · intro i hi
    refine ⟨div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _),div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _),?_⟩
    intro z hz; exact ⟨xmax i hz,ymax i hz⟩
  · have use (z : ℤ→ℝ) (hz : ∀ i,z i∈I) := S u su c (2*B) (by positivity) s
      (fun i => {(z i,ℓ i)}) (fun i _ => singleton_nonempty _) (fun i hi w hw => by
        obtain rfl := mem_singleton_iff.mp hw
        obtain ⟨lo,up,lp,small⟩ := band i hi
        refine ⟨lo,up,?_⟩; intro z' hz'
        have left := (hz i).1; have right := (hz i).2
        exact ⟨by linarith only [left,hz'.1,bp],by linarith only [right,hz'.2,small]⟩)
    have rows := (use x hx).1
    have cols := (use y hy).2
    simp only [image_singleton,csSup_singleton,show 3*(2*B)=6*B by ring] at rows cols
    have ft (i : ℤ) : (∫ t in x i..x i+ℓ i,u t)=F (x i+ℓ i)-F (x i) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dF t) (su.continuous.intervalIntegrable _ _)
    simp only [ft] at rows
    have sqab (a b : ℝ) : (|a|/b)^2=(a/b)^2 := by rw [div_pow,div_pow,sq_abs]
    simpa only [P,G,A,V,m,d,sqab] using And.intro rows cols
end KS.Stability