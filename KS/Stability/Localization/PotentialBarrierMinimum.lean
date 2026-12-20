import KS.Stability.Localization.PotentialBackwardBarrier
open Set
namespace KS.Stability
/-- The sublevel witness and all four boundary comparisons force a lower
parabola with negative Hamiltonian at an actual interior contact. -/
theorem local_backward_barrier_minimum (F : ℝ × ℝ → ℝ)
    (A T l h t x ε H : ℝ) (Tt : T<t) (ep : 0<ε) :
    let S := Icc A T ×ˢ Icc l h
    let fee := fun z : ℝ × ℝ => ((z.2-x)^2/2+ε)/(t-z.1)
    ContinuousOn F S →
    (∃ z∈S,F z+fee z<H) →
    (∀ z∈S,z.1=A ∨ z.1=T ∨ z.2=l ∨ z.2=h → H≤F z+fee z) →
    ∃ z∈Ioo A T ×ˢ Ioo l h,∃ K : ℝ,
      (∀ w∈S,K-fee w≤F w) ∧ K-fee z=F z ∧
      let ψ := fun a b : ℝ => K-((b-x)^2/2+ε)/(t-a)
      ∃ V P : ℝ,HasDerivAt (fun a => ψ a z.2) V z.1 ∧ HasDerivAt (ψ z.1) P z.2 ∧ V+P^2/2<0 := by
  intro S fee fc ⟨z,hz,cheap⟩ wall
  have feeC : ContinuousOn fee S := by
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro w hw; exact ne_of_gt (sub_pos.mpr (lt_of_le_of_lt hw.1.2 Tt))
  obtain ⟨w,hw,minim⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn ⟨z,hz⟩ (fc.add feeC)
  have mw (v : ℝ × ℝ) (hv : v∈S) : F w+fee w≤F v+fee v := minim hv
  have bad := (mw z hz).trans_lt cheap
  have ne : ¬(w.1=A ∨ w.1=T ∨ w.2=l ∨ w.2=h) := fun e => bad.not_ge (wall w hw e)
  have hi : w∈Ioo A T ×ˢ Ioo l h :=
    ⟨⟨lt_of_le_of_ne hw.1.1 (fun e => ne (.inl e.symm)),lt_of_le_of_ne hw.1.2 (fun e => ne (.inr (.inl e)))⟩,
      ⟨lt_of_le_of_ne hw.2.1 (fun e => ne (.inr (.inr (.inl e.symm)))),lt_of_le_of_ne hw.2.2 (fun e => ne (.inr (.inr (.inr e))))⟩⟩
  refine ⟨w,hi,F w+fee w,fun v hv => by linarith only [mw v hv],by ring,-((w.2-x)^2/2+ε)/(t-w.1)^2,-(w.2-x)/(t-w.1),?_⟩
  exact local_backward_action_jets t x w.1 w.2 ε (F w+fee w) (hi.1.2.trans Tt) ep
end KS.Stability