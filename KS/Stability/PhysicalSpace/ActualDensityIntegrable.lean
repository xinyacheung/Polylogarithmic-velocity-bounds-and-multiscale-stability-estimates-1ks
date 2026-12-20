import KS.Stability.PhysicalSpace.ActualSpatialBudget

open Set Filter MeasureTheory
open scoped ENNReal BigOperators

namespace KS.Stability

theorem actual_density_integrable {k : ℕ} (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (h θ : Fin k → ℝ)
    (hh : ∀ j, 0 < h j) {t : ℝ} (ht : 0 < t)
    (P : H1) (Z : H2) (hZ : h2ToL2 Z = h1D1 P) :
    let B := fun x => ∑ j, physicalKSHeightWeight φ hφ (h j) (θ j) t x
    let A := deriv B
    let W := fun x => (h1Representative P x).re
    Integrable (fun x => linearizedHeightWeakJetDensity (B x) (A x) (deriv A x) 0 (W x)
      (h2Representative0 Z x).re (h2Representative1 Z x).re) := by
  let B := fun x => ∑ j, physicalKSHeightWeight φ hφ (h j) (θ j) t x
  let A := deriv B
  let W := fun x => (h1Representative P x).re
  let Y := fun x => Real.exp (-B x)*W x
  obtain ⟨hb,_,K,hK⟩ := physicalKSLayerWeight_spatial φ hφ h θ hh ht
  obtain ⟨hW,h1,h2,_,_,_⟩ := actual_slice P Z hZ
  obtain ⟨_,_,_,_,_,hp,hd,hz,hhx,htx,hw⟩ :=
    conjugated_actual_regularity φ hφ h θ hh ht P Z hZ
  have hs {f : ℝ → ℝ} (hf : MemLp f 2 volume) : Integrable (fun x => (f x)^2) :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have H := ((((hs (hd.add hz)).neg).add (hs ((htx.const_mul 2).add hhx))).add (hs hp)).sub (hs hw)
  apply H.congr
  filter_upwards [linearizedHeight_conjugation_to_jet_ae B W (fun _ => 0) hb hK hW] with x hx
  change deriv W = _ at h1
  change deriv (deriv W) = _ at h2
  rw [h2,h1] at hx
  simpa only [Pi.sub_apply,Pi.add_apply,Pi.neg_apply,mul_assoc,zero_mul,add_zero] using hx

end KS.Stability
