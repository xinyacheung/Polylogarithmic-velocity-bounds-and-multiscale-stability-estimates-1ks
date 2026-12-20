import KS.Stability.Ritz.ModeLedgerACReflection
open Set MeasureTheory Filter
namespace KS.Stability.RitzModeLedger

theorem parity_deriv (σ : ℝ) (f : ℝ→ℝ) (x : ℝ)
    (hp:DifferentiableAt ℝ f x) (hn:DifferentiableAt ℝ f (-x)) :
    HasDerivAt (parityPart σ f) (parityPart (-σ) (deriv f) x) x := by
  have H := ((hp.hasDerivAt.add ((hn.hasDerivAt.comp x (hasDerivAt_neg x)).const_mul σ)).div_const 2)
  have eq : parityPart (-σ) (deriv f) x=(deriv f x+σ*(deriv f (-x)* -1))/2 := by dsimp only [parityPart];ring
  rw [eq];exact H

theorem parity_ac (σ : ℝ) (f : ℝ→ℝ) (ac:∀ a b,AbsolutelyContinuousOnInterval f a b)
    (a b : ℝ) : AbsolutelyContinuousOnInterval (parityPart σ f) a b := by
  have H:=(ac a b).add ((ac_reflect f ac a b).const_mul σ)
  apply (H.const_mul (1/2:ℝ)).congr
  intro x _;dsimp [parityPart];ring

theorem parity_jets (σ : ℝ) (f : ℝ→ℝ) (ac:∀ a b,AbsolutelyContinuousOnInterval f a b)
    (ad:∀ a b,AbsolutelyContinuousOnInterval (deriv f) a b) :
    (deriv (parityPart σ f)=parityPart (-σ) (deriv f)) ∧
    (deriv (deriv (parityPart σ f)) =ᵐ[volume] parityPart σ (deriv (deriv f))) ∧
    (∀ a b,AbsolutelyContinuousOnInterval (deriv (parityPart σ f)) a b) ∧
    DifferentiableAt ℝ (parityPart σ f) 0 := by
  have fd (x:ℝ):= (ac_first_derivative f ac ad x).differentiableAt
  have id : deriv (parityPart σ f)=parityPart (-σ) (deriv f):=funext fun x=>(parity_deriv σ f x (fd x) (fd (-x))).deriv
  refine ⟨id,?_,by rw [id];exact parity_ac (-σ) (deriv f) ad,(parity_deriv σ f 0 (fd 0) (fd (-0))).differentiableAt⟩
  have D:=ac_ae_deriv (deriv f) ad
  have R:=(Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae D
  rw [id]
  filter_upwards [D,R] with x hx hr
  simpa only [neg_neg] using (parity_deriv (-σ) (deriv f) x hx hr).deriv

theorem parity_curvature_mem (σ : ℝ) (f : ℝ→ℝ) (ac:∀ a b,AbsolutelyContinuousOnInterval f a b)
    (ad:∀ a b,AbsolutelyContinuousOnInterval (deriv f) a b)
    (gi:MemLp (deriv (deriv f)) 2 volume) :
    MemLp (deriv (deriv (parityPart σ f))) 2 ritzHalfMeasure := by
  have N:=gi.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure ℝ))
  have C:=(gi.add (N.const_mul σ)).const_mul (1/2:ℝ)
  have eq : parityPart σ (deriv (deriv f)) = (fun x=>(1/2:ℝ)*(deriv (deriv f) x+σ*deriv (deriv f) (-x))) := by
    funext x;dsimp only [parityPart];ring
  have H : MemLp (parityPart σ (deriv (deriv f))) 2 volume := by rw [eq];exact C
  apply (H.ae_eq (parity_jets σ f ac ad).2.1.symm).mono_measure
  exact Measure.restrict_le_self

end KS.Stability.RitzModeLedger
