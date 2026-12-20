import KS.Stability.PhysicalSpace.ActualMaterialSplit

open Set Filter MeasureTheory
namespace KS.Stability

theorem signed_integral_split (f j q e err g s y : ℝ → ℝ) (θ : ℝ)
    (hj : Integrable j) (hq : Integrable (fun x => q x*y x))
    (he : Integrable (fun x => e x*y x)) (herr : Integrable (fun x => err x*y x))
    (hg : Integrable (fun x => g x*y x)) (hs : Integrable (fun x => s x*y x))
    (hf : ∀ᵐ x ∂volume, f x = j x+(q x/2-(θ/2)*e x+err x/2-g x/2-s x/4)*y x) :
    Integrable f ∧ (∫ x, f x) = (∫ x, j x)+(∫ x, q x*y x)/2-(θ/2)*(∫ x, e x*y x)+
      (∫ x, err x*y x)/2-(∫ x, g x*y x)/2-(∫ x, s x*y x)/4 := by
  let a := fun x => (1/2 : ℝ)*(q x*y x)
  let b := fun x => (θ/2)*(e x*y x)
  let c := fun x => (1/2 : ℝ)*(err x*y x)
  let d := fun x => (1/2 : ℝ)*(g x*y x)
  let v := fun x => (1/4 : ℝ)*(s x*y x)
  have ha : Integrable a := hq.const_mul _
  have hb : Integrable b := he.const_mul _
  have hc : Integrable c := herr.const_mul _
  have hd : Integrable d := hg.const_mul _
  have hv : Integrable v := hs.const_mul _
  have h : f =ᵐ[volume] j+a-b+c-d-v := by
    filter_upwards [hf] with x hx
    rw [hx]; dsimp only [Pi.sub_apply,Pi.add_apply,a,b,c,d,v]; ring
  have H := ((((hj.add ha).sub hb).add hc).sub hd).sub hv
  refine ⟨H.congr h.symm,?_⟩
  rw [integral_congr_ae h]
  simp only [Pi.sub_apply,Pi.add_apply]
  rw [integral_sub (f := fun x => j x+a x-b x+c x-d x) ((((hj.add ha).sub hb).add hc).sub hd) hv,
    integral_sub (f := fun x => j x+a x-b x+c x) (((hj.add ha).sub hb).add hc) hd,
    integral_add (f := fun x => j x+a x-b x) ((hj.add ha).sub hb) hc,
    integral_sub (f := fun x => j x+a x) (hj.add ha) hb,integral_add hj ha]
  simp only [a,b,c,d,v,integral_const_mul]
  ring

end KS.Stability
