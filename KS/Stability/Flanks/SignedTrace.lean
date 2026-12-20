import KS.Stability.FiniteIntervals.HLReversePrefixTrace
import KS.Stability.Flanks.TraceData
open Set Filter MeasureTheory SchwartzMap intervalIntegral
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Scalar age integrating factors preserve the weak physical end trace
and the strong trace at the given terminal datum. The same canonical
cell can therefore pass an interior dissipative rate to its endpoints. -/
theorem macro_flank_signed_rate_trace
    {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {T : ℝ≥0} {n : ℕ} {M : ℝ} {f : CellL2}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (s left width v e : ℝ)
    (W : ReverseClampedEvolution φ hφ s (affineWall T left v) (affineWall T width e) v e M f)
    (sp : 0<s) (wide : ∀ t : TimeInterval T,0<affineWall T width e t)
    (R : ℝ) (rp : 0<R) (K : ℝ) (kp : 0<K)
    (rate D : ℝ→ℝ) (ir : IntervalIntegrable rate volume 0 T.val)
    (iD : IntervalIntegrable D volume 0 T.val) :
    let θ := projIcc 0 T.val T.property
    let X:=ancestorReverseChart s T.val left width v e
    let g:=physicalTwoFlankWeight φ hφ R rp K (31/25) (5/4)
    let q:=fun z=>actualAncestorReverseWeight j s T.val left width v e z/g (X z).1 (X z).2
    let E := fun r=>roughCellPair (fun y=>q (r,y)) (W.agePath (θ r)) (W.agePath (θ r))
    let F := fun r=> ∫ u in (0:ℝ)..r,rate u
    let c := fun r=>Real.exp (-F r)
    (∀ a b,0<a → a<b → b<T.val →
      c b*E b-c a*E a≤ -(∫ r in a..b,c r*D r)) →
    c T.val*E T.val+(∫ r in 0..T.val,c r*D r)≤E 0 := by
  intro θ X g q E F c interior
  obtain ⟨U,weak,norm,init⟩:=macro_flank_trace_data left width v e W sp wide j R rp K kp
  let V := fun t => Real.exp (-F (θ t).val/2)
  let Z := fun t => V t • U t
  have Fc : ContinuousOn F (Icc 0 T.val) := by
    simpa only [uIcc_of_le T.property] using continuousOn_primitive_interval' ir left_mem_uIcc
  have qC : Continuous (fun t=>F (θ t).val) :=
    Fc.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h:=T.property))) (fun _=>(θ _).property)
  have Vc : Continuous V := Real.continuous_exp.comp (qC.neg.div_const 2)
  have weakZ (x : CellL2) : Continuous (fun t=>inner ℝ (Z t) x) := by
    simpa only [Z,real_inner_smul_left,Pi.mul_def] using Vc.mul (weak x)
  have v0 (t : ℝ) : 0≤V t := Real.exp_nonneg _
  have normZ (t : ℝ) : ‖Z t‖^2=(V t)^2*‖U t‖^2 := by
    simp only [Z,norm_smul,Real.norm_of_nonneg (v0 t),mul_pow]
  have z0 : ContinuousAt (fun t=>‖Z t‖^2) 0 := by
    simp_rw [normZ]
    have ini : ContinuousAt (fun r=>‖U r‖^2) 0 := by rw [funext norm]; exact init
    exact (Vc.continuousAt.pow 2).mul ini
  have eU (r : ℝ) (hr : r∈Icc 0 T.val) : ‖U r‖^2=E r := by
    rw [norm]
    change roughCellPair (fun y=>q ((θ r).val,y)) (W.agePath (θ r)) (W.agePath (θ r))=_
    have eqr : (θ r).val=r := congrArg Subtype.val (projIcc_of_mem T.property hr)
    rw [eqr]
  have scale (t : ℝ) (ht : t∈Icc 0 T.val) : ‖Z t‖^2=c t*E t := by
    rw [normZ,eU t ht]
    congr 1
    dsimp only [V,c]
    rw [congrArg Subtype.val (projIcc_of_mem T.property ht),pow_two,←Real.exp_add]
    congr 1
    ring
  have cC : ContinuousOn c (Icc 0 T.val) := Real.continuous_exp.continuousOn.comp Fc.neg (mapsTo_univ ..)
  have int : IntervalIntegrable (fun r=>-(c r*D r)) volume 0 T.val :=
    (iD.continuousOn_mul (by simpa only [uIcc_of_le T.property] using cC)).neg
  have H := finite_HL_signed_endpoint Z (fun r=>-(c r*D r)) T.property weakZ z0 int (by
    intro a b a0 ab bT
    rw [scale b ⟨a0.le.trans ab.le,bT.le⟩,scale a ⟨a0.le,ab.le.trans bT.le⟩,intervalIntegral.integral_neg]
    exact interior a b a0 ab bT)
  rw [scale T.val ⟨T.property,le_rfl⟩,scale 0 ⟨le_rfl,T.property⟩,intervalIntegral.integral_neg] at H
  have cc : c 0=1 := by simp [c,F]
  rw [cc,one_mul] at H
  linarith only [H]


end KS.Stability

