import KS.Stability.Clamped.TestEvolution
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology
namespace KS.Stability
variable {n : ℕ}

theorem section_combination_rep (z : Fin n → CellL2) (b : Fin n → ℝ → ℝ)
    (h : ∀ i,ClampedRep (z i) (b i)) (c : Fin n → ℝ) :
    ClampedRep (∑ i,c i • z i) (fun y => ∑ i,c i*b i y) := by
  have H (s : Finset (Fin n)) : ClampedRep (∑ i ∈ s,c i • z i) (fun y => ∑ i ∈ s,c i*b i y) := by
    induction s using Finset.induction_on with
    | empty => simpa [ClampedRep] using
        (show ClampedRep (0 : CellL2) (fun _ => 0) from
          ⟨contDiff_const,rfl,rfl,by simp,by simp,(Lp.coeFn_zero ..).symm⟩)
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      let F := fun y => ∑ j ∈ s,c j*b j y
      let v := ∑ j ∈ s,c j • z j
      have hh : ClampedRep v F := ih
      have dh (y : ℝ) : HasDerivAt (fun x => c i*b i x+F x) (c i*deriv (b i) y+deriv F y) y :=
        ((((h i).1.differentiable (by decide) y).hasDerivAt.const_mul (c i)).add
        ((hh.1.differentiable (by decide) y).hasDerivAt))
      refine ⟨(contDiff_const.mul (h i).1).add hh.1,by simpa only [(h i).2.1,mul_zero,zero_add] using hh.2.1,
        by simpa only [(h i).2.2.1,mul_zero,zero_add] using hh.2.2.1,?_,?_,?_⟩
      · rw [(dh 0).deriv,(h i).2.2.2.1,hh.2.2.2.1]; ring
      · rw [(dh 1).deriv,(h i).2.2.2.2.1,hh.2.2.2.2.1]; ring
      · filter_upwards [(h i).2.2.2.2.2,hh.2.2.2.2.2,Lp.coeFn_smul (c i) (z i),Lp.coeFn_add (c i • z i) v] with y hy hF hs ha
        change c i*b i y+F y = _
        rw [hy,hF,ha]; change _ = (c i • z i) y+v y; rw [hs]; rfl
  exact H Finset.univ

theorem cell_jet_identity {z : CellL2} {f g : ℝ → ℝ}
    (hf : ClampedRep z f) (hg : ClampedRep z g) :
    ∀ m : ℕ,∀ y ∈ Ioo (0:ℝ) 1, iteratedDeriv m f y=iteratedDeriv m g y := by
  have he := hf.2.2.2.2.2.trans hg.2.2.2.2.2.symm
  have he' : f =ᵐ[volume.restrict (Ioo (0:ℝ) 1)] g := by rwa [restrict_Ioo_eq_restrict_Ioc]
  have hfg := Measure.eqOn_open_of_ae_eq (μ := volume) he' isOpen_Ioo hf.1.continuous.continuousOn hg.1.continuous.continuousOn
  intro m y hy
  exact (hfg.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hy)).iteratedDeriv_eq m

end KS.Stability