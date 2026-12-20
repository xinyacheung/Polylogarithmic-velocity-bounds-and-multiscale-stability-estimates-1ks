import KS.Stability.Reverse.ActualDriftFlux
import KS.Stability.Reverse.ActualDriftPair

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators

namespace KS.Stability

/-- On the forward chart, wall dilation cancels exactly against the
half-density term. The remaining transport term carries the forward
sign and the physical pressure is (U_x/2). -/
theorem actual_forward_clamped_drift_flux (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p dp z : CellL2} (H : C1ZeroExtension p dp z)
    (t l w v e : ℝ) (ht : 0<t) (hw : 0<w) (q dq : C(ℝ,ℝ))
    (hq : ∀ y,HasDerivAt q (dq y) y) :
    let U := physicalKSHeightSlope φ hφ t
    let x := fun y : ℝ => l+w*y
    let β := fun y : ℝ => (v+e*y-U (x y))/w
    let P := jetRep z
    let D := jetDRep z
    (∫ y in (0:ℝ)..1,-β y*P y*(q y*D y+dq y*P y)+
      (deriv U (x y)-e/(2*w))*q y*(P y)^2)=
      roughCellPair (fun y => -β y*dq y/2+deriv U (x y)/2*q y) p p := by
  intro U x β P D
  have C : ContDiff ℝ 1 U := (physicalKSHeightSlope_space_contDiff_four φ hφ ht).of_le (by norm_num)
  have xc : Continuous x := continuous_const.add (continuous_const.mul continuous_id)
  let bc : C(ℝ,ℝ) := ⟨fun y => -β y,(((continuous_const.add
    (continuous_const.mul continuous_id)).sub (C.continuous.comp xc)).div_const w).neg⟩
  let db : C(ℝ,ℝ) := ⟨fun y => -(e-(deriv U (x y))*w)/w,
    ((continuous_const.sub (((contDiff_one_iff_deriv.mp C).2.comp xc).mul continuous_const)).neg).div_const w⟩
  have bd (y : ℝ) : HasDerivAt bc (db y) y := by
    have X : HasDerivAt x w y := by
      simpa only [x,id_eq,mul_one] using ((hasDerivAt_id y).const_mul w).const_add l
    have vel := (((C.differentiable (by norm_num)) (x y)).hasDerivAt).comp y X
    have aff : HasDerivAt (fun y : ℝ => v+e*y) e y := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id y).const_mul e).const_add v
    change HasDerivAt (fun z => -β z) (-(e-deriv U (x y)*w)/w) y
    simpa only [β,neg_div,Function.comp_apply] using ((aff.fun_sub vel).div_const w).fun_neg
  let Q := fun y => deriv U (x y)*q y
  have hQ : Continuous Q := ((contDiff_one_iff_deriv.mp C).2.comp xc).mul q.continuous
  have hp : Continuous P := H.regular.continuous
  have hd : Continuous D := (contDiff_one_iff_deriv.mp H.regular).2.congr
    (fun x => (H.derivative x).deriv)
  have hQP : Continuous (fun y => Q y*(P y)^2) := hQ.mul (hp.pow 2)
  let L := fun y => -β y*P y*(q y*D y+dq y*P y)+(-(e/(2*w)))*q y*(P y)^2
  have iL : IntervalIntegrable L volume 0 1 := by
    have hβ : Continuous β := ((continuous_const.add (continuous_const.mul continuous_id)).sub
      (C.continuous.comp xc)).div_const w
    have hh : Continuous L := by
      exact (((hβ.neg.mul hp).mul ((q.continuous.mul hd).add (dq.continuous.mul hp))).add
        ((continuous_const.mul q.continuous).mul (hp.pow 2)))
    exact hh.intervalIntegrable 0 1
  have eL : (fun y => -β y*P y*(q y*D y+dq y*P y)+
      (deriv U (x y)-e/(2*w))*q y*(P y)^2)=fun y => L y+Q y*(P y)^2 := by
    funext y
    dsimp only [L,Q]
    ring
  have FL := reverse_clamped_drift_flux H q dq bc db (-(e/(2*w))) hq bd
  change (∫ y in (0:ℝ)..1,L y)=_ at FL
  rw [eL,intervalIntegral.integral_add iL (hQP.intervalIntegrable 0 1),FL,
    intervalIntegral.integral_of_le zero_le_one]
  unfold roughCellPair
  have he : (∫ y,Q y*(P y)^2 ∂cellMeasure)=∫ y,Q y*(p y*p y) ∂cellMeasure := by
    apply integral_congr_ae
    filter_upwards [H.valueRep] with y hy
    change Q y*(jetRep z y)^2=_
    rw [hy,sq]
  rw [he]
  have ip (F : ℝ → ℝ) (hF : Continuous F) :
      Integrable (fun y => F y*(p y*p y)) cellMeasure := by
    refine ((hF.mul (hp.mul hp)).integrableOn_Ioc).congr ?_
    exact H.valueRep.mono (fun y hy => by change F y*(P y*P y)=F y*(p y*p y);rw [hy])
  have i₁ := ip (fun y => (bc y*dq y/2+(-(e/(2*w))-db y/2)*q y)) (by fun_prop)
  have i₂ := ip Q hQ
  rw [←integral_add i₁ i₂]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  change ((-β y)*dq y/2+(-(e/(2*w))- (-(e-deriv U (x y)*w)/w)/2)*q y)*(p y*p y)+
    (deriv U (x y)*q y)*(p y*p y)=_
  field_simp [hw.ne']
  ring

theorem actual_forward_clamped_drift_pair (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p dp z : CellL2} (H : C1ZeroExtension p dp z)
    (t l w v e : ℝ) (ht : 0<t) (hw : 0<w) (q dq : C(ℝ,ℝ)) (hq : ∀ x,HasDerivAt q (dq x) x)
    (b c : CellCoeffs)
    (bc : ∀ y : Icc (0:ℝ) 1,b y= -(v+e*y.val-physicalKSHeightSlope φ hφ t (l+w*y.val))/w ∧
      c y=deriv (physicalKSHeightSlope φ hφ t) (l+w*y.val)-e/(2*w)) :
    let U := physicalKSHeightSlope φ hφ t
    let x := fun y : ℝ => l+w*y
    let β := fun y : ℝ => (v+e*y-U (x y))/w
    let P := cellMulC q p
    let D := cellMulC q dp+cellMulC dq p
    inner ℝ p (cellMultiplication b D+cellMultiplication c P) =
      roughCellPair (fun y => -β y*dq y/2+deriv U (x y)/2*q y) p p := by
  intro U x β P D
  apply Eq.trans _ (actual_forward_clamped_drift_flux φ hφ H t l w v e ht hw q dq hq)
  rw [MeasureTheory.L2.inner_def,intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae (μ := cellMeasure)
  filter_upwards [Lp.coeFn_add (cellMultiplication b D) (cellMultiplication c P),
    cell_product_ae b D,cell_product_ae c P,cell_mulC_ae q p,
    Lp.coeFn_add (cellMulC q dp) (cellMulC dq p),cell_mulC_ae q dp,cell_mulC_ae dq p,
    H.valueRep,H.derivativeRep,ae_restrict_mem (μ := (volume:Measure ℝ)) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))]
    with y a i j k d m n pv dv hy
  have B := (bc (clipToInterval y)).1
  have C := (bc (clipToInterval y)).2
  have clip : (clipToInterval y).val=y := congrArg Subtype.val (projIcc_of_mem zero_le_one (mem_Icc_of_Ioc hy))
  rw [clip] at B C
  change (cellMultiplication b D) y=b (clipToInterval y)*D y at i
  change (cellMultiplication c P) y=c (clipToInterval y)*P y at j
  change P y=q y*p y at k
  change D y=(cellMulC q dp) y+(cellMulC dq p) y at d
  simp only [Real.inner_apply,a,Pi.add_apply,i,j,k,d,m,n,B,C,pv,dv]
  ring

end KS.Stability
