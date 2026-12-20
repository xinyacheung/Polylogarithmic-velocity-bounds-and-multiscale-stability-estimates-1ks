import KS.Stability.Reverse.JointAffineStaticTailPrice
import KS.Stability.Reverse.JointAffineCoreExtension
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Truncate a full-line static gap onto a growing normalized core with free traces.
The only lost margin is the exponentially small affine-tail price. -/
theorem reverse_joint_static_core_truncation {κ C : ℝ} (hk : 0<κ) (cp : 0≤C) :
    ∃ B : ℝ,0≤B ∧ ∀ (w b v : ℝ → ℝ) (ν H : ℝ),0≤H →
    Continuous w → Continuous b → Continuous v →
    (∀ x,H≤|x| → |b x|≤C*Real.exp (-κ*|x|) ∧ |v x|≤C*Real.exp (-κ*|x|)) →
    (∀ (G : ℝ → ℝ),ContDiff ℝ 1 G → (∀ l u,AbsolutelyContinuousOnInterval (deriv G) l u) →
      Integrable (fun x => (deriv (deriv G) x)^2) →
      ν*((G 0)^2+(deriv G 0)^2+(∫ x,(deriv (deriv G) x)^2))≤
        ∫ x,w x*(deriv (deriv G) x)^2+b x*(deriv G x)^2+v x*(G x)^2) →
    ∀ (F : ℝ → ℝ),ContDiff ℝ 1 F → AbsolutelyContinuousOnInterval (deriv F) (-H) H →
    IntervalIntegrable (fun x => (deriv (deriv F) x)^2) volume (-H) H →
    let E := ∫ x in (-H)..H,(deriv (deriv F) x)^2
    (ν-B*Real.exp (-(κ/2)*H))*((F 0)^2+(deriv F 0)^2+E)≤
      ∫ x in (-H)..H,w x*(deriv (deriv F) x)^2+b x*(deriv F x)^2+v x*(F x)^2 := by
  obtain ⟨B,hB,T⟩ := reverse_joint_affine_static_tail_price hk cp
  refine ⟨B,hB,?_⟩
  intro w b v ν H hp cw cb cv tail gap F cf ac iq E
  let I := Ioo (-H) H
  let J := Ioc (-H) H
  let O := {x : ℝ | H≤|x|}
  have hh : -H≤H := by linarith
  obtain ⟨G,cg,ad,vals,sl,dd,ig,energy⟩ := reverse_joint_affine_core_extension F hh cf ac iq
  let S := fun x => b x*(deriv G x)^2+v x*(G x)^2
  let Q := fun x => w x*(deriv (deriv G) x)^2+S x
  let R := fun x => w x*(deriv (deriv F) x)^2+b x*(deriv F x)^2+v x*(F x)^2
  have P := T G b v H (fun _ _ => cg.contDiffOn.absolutelyContinuousOnInterval) ad ig cg.continuous cb.measurable cv.measurable tail
  change IntegrableOn S O ∧ |∫ x in O,S x|≤_ at P
  have OI : O=Iᶜ := by ext x; change H≤|x| ↔ ¬(-H<x ∧ x<H); rw [←abs_lt,not_lt]
  have ri : IntervalIntegrable R volume (-H) H :=
    ((iq.continuousOn_mul cw.continuousOn).add ((cb.continuousOn.mul (ac.continuousOn.pow 2)).intervalIntegrable)).add
      ((cv.mul (cf.continuous.pow 2)).intervalIntegrable _ _)
  have qc : Q=ᵐ[volume.restrict I] R := by
    filter_upwards [ae_restrict_of_ae dd,ae_restrict_mem (show MeasurableSet I from measurableSet_Ioo)] with x dx hx
    have hu : x∈Icc (-H) H := mem_Icc_of_Ioo hx
    dsimp only [Q,R,S]
    rw [dx,indicator_of_mem (show x∈Ioc (-H) H from ⟨hx.1,hx.2.le⟩),vals hu,sl hu]
    ring
  have nz : ∀ᵐ x ∂volume,x≠H := by rw [ae_iff]; simp
  have qo : Q=ᵐ[volume.restrict O] S := by
    filter_upwards [ae_restrict_of_ae dd,ae_restrict_of_ae nz,ae_restrict_mem (show MeasurableSet O by rw [OI]; exact measurableSet_Ioo.compl)] with x dx ne hx
    have hj : x∉Ioc (-H) H := by
      intro h; rw [OI] at hx; exact hx ⟨h.1,lt_of_le_of_ne h.2 ne⟩
    dsimp only [Q]
    rw [dx,indicator_of_notMem hj]; ring
  have ir : IntegrableOn R I := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hh).1 ri).mono_set Ioo_subset_Ioc_self
  have iQ : Integrable Q := by
    rw [←integrableOn_univ,←union_compl_self I,integrableOn_union,←OI]
    exact ⟨ir.congr qc.symm,P.1.congr qo.symm⟩
  have split : (∫ x,Q x)=(∫ x in (-H)..H,R x)+(∫ x in O,S x) := by
    have T := integral_add_compl (s:=I) measurableSet_Ioo iQ
    rw [←OI,integral_congr_ae qc,integral_congr_ae qo] at T
    rw [intervalIntegral.integral_of_le hh,integral_Ioc_eq_integral_Ioo]
    exact T.symm
  have z : 0∈Icc (-H) H := ⟨by linarith,hp⟩
  have p := gap G cg ad ig
  have eqQ : (fun x => w x*(deriv (deriv G) x)^2+b x*(deriv G x)^2+v x*(G x)^2)=Q := funext (fun x => add_assoc _ _ _)
  rw [eqQ] at p
  change ν*((G 0)^2+(deriv G 0)^2+(∫ x,(deriv (deriv G) x)^2))≤∫ x,Q x at p
  rw [vals z,sl z,energy,split] at p
  have bound := (le_abs_self _).trans P.2
  rw [vals z,sl z,energy] at bound
  dsimp only [E,R] at *
  linarith only [p,bound]
end KS.Stability
