import KS.Stability.PhysicalSpace.LinearizedHeightPositiveElapsedSlope
import KS.Stability.PhysicalSpace.LinearizedHeightTrueJet

open Set Filter MeasureTheory SchwartzMap LineDeriv
open scoped NNReal BoundedContinuousFunction

namespace KS.Stability

set_option maxHeartbeats 1300000 in
/-- All positive physical times use the same measurable real jet of the
actual integral tangent. The extension away from the interval does not
enter any energy. -/
theorem IsPhysicalLinearizedHeight.exists_measurable_positive_elapsed_jet
    (φ₀ : H1) (hφ : star (h1ToL2 φ₀) = h1ToL2 φ₀) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T, H1))
    (hP : IsPhysicalLinearizedHeight φ₀ hφ s T P₀ P) :
    let I := Ioc (0 : ℝ) (T : ℝ)
    let w : I → TimeInterval T := fun t => ⟨t,⟨t.property.1.le,t.property.2⟩⟩
    ∃ (Z : C(I,H2)) (G : Fin 3 → ℝ × ℝ → ℝ),
      (∀ r, h2ToL2 (Z r) = h1D1 (P (w r))) ∧ (∀ j, Measurable (G j)) ∧
      ∀ r : I, ∀ x : ℝ,
        G 0 ((s : ℝ)+(r : ℝ),x) = (h1Representative (P (w r)) x).re ∧
        G 1 ((s : ℝ)+(r : ℝ),x) = (h2Representative0 (Z r) x).re ∧
        G 2 ((s : ℝ)+(r : ℝ),x) = (h2Representative1 (Z r) x).re := by
  dsimp only
  let I := Ioc (0 : ℝ) (T : ℝ)
  let w : I → TimeInterval T := fun t => ⟨t,⟨t.property.1.le,t.property.2⟩⟩
  let u := fun t : ℝ => Set.projIcc 0 (T : ℝ) T.property (t-s)
  obtain ⟨Z,hZ⟩ := hP.exists_continuous_positive_elapsed_H2_slope φ₀ hφ s T P₀ P
  let jset : Set (ℝ × ℝ) := I ×ˢ univ
  let base : jset → I := fun p => ⟨p.val.1,p.property.1⟩
  have hbase : Continuous base := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  let ev₁ : jset → ℝ := fun p => (h2Representative0 (Z (base p)) p.val.2).re
  let ev₂ : jset → ℝ := fun p => (h2Representative1 (Z (base p)) p.val.2).re
  have h₁c : Continuous ev₁ := Complex.continuous_re.comp
    ((h2Representative0.continuous.comp (Z.continuous.comp hbase)).eval
      (continuous_snd.comp continuous_subtype_val))
  have h₂c : Continuous ev₂ := Complex.continuous_re.comp
    ((h2Representative1.continuous.comp (Z.continuous.comp hbase)).eval
      (continuous_snd.comp continuous_subtype_val))
  let inc : jset → ℝ × ℝ := Subtype.val
  have hin : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe (measurableSet_Ioc.prod MeasurableSet.univ)
  let ext₁ := Function.extend inc ev₁ (fun _ => (0 : ℝ))
  let ext₂ := Function.extend inc ev₂ (fun _ => (0 : ℝ))
  let move := fun p : ℝ × ℝ => (p.1-s,p.2)
  have hmove : Measurable move := (measurable_fst.sub_const (s : ℝ)).prodMk measurable_snd
  let G₀ : ℝ × ℝ → ℝ := fun p => (h1Representative (P (u p.1)) p.2).re
  let G₁ := ext₁ ∘ move
  let G₂ := ext₂ ∘ move
  let G : Fin 3 → ℝ × ℝ → ℝ := ![G₀,G₁,G₂]
  have hu : Continuous u := continuous_projIcc.comp (continuous_id.sub continuous_const)
  have h0 : Measurable G₀ :=
    (Complex.continuous_re.comp
      ((h1Representative.continuous.comp (P.continuous.comp (hu.comp continuous_fst))).eval
        continuous_snd)).measurable
  have h1 : Measurable G₁ := (hin.measurable_extend h₁c.measurable measurable_const).comp hmove
  have h2 : Measurable G₂ := (hin.measurable_extend h₂c.measurable measurable_const).comp hmove

  refine ⟨Z,G,hZ,?_,?_⟩
  · intro j
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
  · intro r x
    have huEq : u ((s : ℝ)+(r : ℝ)) = w r := by
      change Set.projIcc 0 (T : ℝ) T.property ((s : ℝ)+(r : ℝ)-s) = w r
      rw [add_sub_cancel_left]
      exact Set.projIcc_of_mem (a := (0 : ℝ)) (b := (T : ℝ)) T.property (w r).property
    let p : jset := ⟨((r : ℝ),x),⟨r.property,mem_univ _⟩⟩
    have hm : move ((s : ℝ)+(r : ℝ),x) = inc p := by
      change ((s : ℝ)+(r : ℝ)-s,x) = ((r : ℝ),x)
      rw [add_sub_cancel_left]
    have h₁p : ext₁ (inc p) = ev₁ p := Function.Injective.extend_apply Subtype.val_injective _ _ _
    have h₂p : ext₂ (inc p) = ev₂ p := Function.Injective.extend_apply Subtype.val_injective _ _ _
    change G₀ _ = _ ∧ ext₁ (move _) = _ ∧ ext₂ (move _) = _
    rw [hm,h₁p,h₂p]
    change (h1Representative (P (u ((s : ℝ)+(r : ℝ)))) x).re = _ ∧ _ ∧ _
    rw [huEq]
    exact ⟨rfl,rfl,rfl⟩


end KS.Stability
