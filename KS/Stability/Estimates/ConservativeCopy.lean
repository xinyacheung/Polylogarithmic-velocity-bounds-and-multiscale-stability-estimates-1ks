import KS.Stability.Estimates.ConservativeOperator

open Set Filter MeasureTheory
open scoped NNReal
namespace KS.Stability

noncomputable def slopeU (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0) :=
  (conservative_operator φ hφ s T).choose

theorem slopeU_agrees (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0)
    (f : realL2Space) (z : Trajectory T)
    (hz : z = slopeMap T (shiftedKSHeightSlope φ hφ s T) f.val z) :
    z = slopeU φ hφ s T f := ((conservative_operator φ hφ s T).choose_spec f).2 z |>.mp hz

theorem translate_real_block (d : ℝ) (f : realL2Space) :
    ∃ g : realL2Space, (g.val : ℝ → ℂ) =ᵐ[volume] (fun x => f.val (x-d)) ∧ ‖g‖ = ‖f‖ := by
  have mp : MeasurePreserving (fun x : ℝ => x-d) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-d)
  let g := Lp.compMeasurePreserving (fun x : ℝ => x-d) mp f.val
  have he := Lp.coeFn_compMeasurePreserving f.val mp
  have hr : star g = g := by
    apply (star_eq_self_iff_ae_im_eq_zero _).mpr
    filter_upwards [he,mp.quasiMeasurePreserving.ae ((star_eq_self_iff_ae_im_eq_zero f.val).mp f.property)]
      with x hx hzero using by simpa only [g,hx,Function.comp_apply] using hzero
  exact ⟨⟨g,hr⟩,he,Lp.norm_compMeasurePreserving f.val mp⟩

/-- The conservative image of the original sharp block is the derivative
of the true compact primitive flow plus the image of its translated copy. -/
theorem conservative_copy_identity (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (a W : ℝ) (hW : 0 < W) (f : realL2Space)
    (hf : ∀ᵐ x ∂volume, x ∉ Ico a (a+W) → f.val x = 0) :
    ∃ (g : realL2Space) (U : H1) (P : C(TimeInterval T,H1)),
      ‖g‖ = ‖f‖ ∧
      (∀ᵐ x ∂volume, x ∉ Ico (a+8*W) (a+9*W) → g.val x = 0) ∧
      IsPhysicalLinearizedHeight φ hφ s T U P ∧
      (∀ᵐ x ∂volume, x ∉ Icc a (a+9*W) → h1ToL2 U x = 0) ∧ ‖h1ToL2 U‖ ≤ 8*W*‖f‖ ∧
      slopeU φ hφ s T f = heightSlopeTrajectory T P + slopeU φ hφ s T g := by
  obtain ⟨U,P,hP,hsup,hD,hN,hEq,_⟩ := compensated_block_flow φ hφ s T a W hW f hf
  obtain ⟨g,hg,hgN⟩ := translate_real_block (8*W) f
  have mp : MeasurePreserving (fun x : ℝ => x-8*W) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-(8*W))
  have he : h1D1 U = (f-g : realL2Space).val := by
    rw [Submodule.coe_sub]
    apply Lp.ext
    filter_upwards [hD,hg,Lp.coeFn_sub f.val g.val] with x hx h₁ h₂
    exact hx.trans (by simpa only [Pi.sub_apply,h₁] using (h₂.symm))
  rw [he] at hEq
  have H := slopeU_agrees φ hφ s T (f-g) _ hEq
  refine ⟨g,U,P,hgN,?_,hP,hsup,hN,?_⟩
  · filter_upwards [hg,mp.quasiMeasurePreserving.ae hf] with x hx hy hnot
    apply hx.trans (hy ?_)
    rintro ⟨hl,hu⟩
    exact hnot ⟨by linarith,by linarith⟩
  · rw [H,map_sub]
    abel

end KS.Stability