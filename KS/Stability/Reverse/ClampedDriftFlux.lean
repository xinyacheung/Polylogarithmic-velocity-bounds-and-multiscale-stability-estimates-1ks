import KS.Stability.Clamped.ReverseZeroExtensionJet
import KS.Stability.Estimates.WeakTestDensityLimit

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- Only the clamped value trace is used for the drift flux. The
half-density term and the derivative of the wall speed enter separately. -/
theorem reverse_clamped_drift_flux {p dp z : CellL2}
    (H : C1ZeroExtension p dp z) (q dq b db : C(ℝ,ℝ)) (c : ℝ)
    (hq : ∀ x,HasDerivAt q (dq x) x) (hb : ∀ x,HasDerivAt b (db x) x) :
    let P := jetRep z
    let D := jetDRep z
    (∫ x in (0:ℝ)..1,b x*P x*(q x*D x+dq x*P x)+c*q x*(P x)^2)=
      roughCellPair (fun x => b x*dq x/2+(c-db x/2)*q x) p p := by
  intro P D
  let L := fun x => b x*P x*(q x*D x+dq x*P x)+c*q x*(P x)^2
  let R := fun x => (b x*dq x/2+(c-db x/2)*q x)*(P x)^2
  let F := fun x => b x*q x*(P x)^2/2
  let F' := fun x => ((db x*q x+b x*dq x)*(P x)^2+b x*q x*(2*P x*D x))/2
  have der (x : ℝ) : HasDerivAt F (F' x) x := by
    convert ((((hb x).mul (hq x)).mul ((H.derivative x).pow 2)).div_const 2) using 1; dsimp only [F,F',P,D,Pi.pow_apply,Pi.mul_apply,Function.comp_apply]; ring
  have cL : Continuous L := by dsimp only [L]; fun_prop
  have cR : Continuous R := by dsimp only [R]; fun_prop
  have cF : Continuous F' := by dsimp only [F']; fun_prop
  have T := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => der x) (cF.intervalIntegrable 0 1)
  have fz : F 0=0 := by simp [F,P,(H.outside 0 (Or.inl le_rfl)).1]
  have fo : F 1=0 := by simp [F,P,(H.outside 1 (Or.inr le_rfl)).1]
  rw [fo,fz,sub_self] at T
  have split : L=fun x => F' x+R x := by
    funext x
    dsimp only [L,F',R]
    ring
  change (∫ x in (0:ℝ)..1,L x)=_
  rw [split,intervalIntegral.integral_add (cF.intervalIntegrable 0 1) (cR.intervalIntegrable 0 1),T,zero_add,
    intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae (μ := cellMeasure)
  filter_upwards [H.valueRep] with y hy
  dsimp only [R,P]
  rw [hy,sq]
end KS.Stability
