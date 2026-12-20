import KS.Stability.Reverse.ActualDriftFlux
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

theorem reverse_actual_drift_pair (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p dp z : CellL2} (H : C1ZeroExtension p dp z)
    (t l w v e : ℝ) (ht : 0<t) (hw : 0<w) (q dq : C(ℝ,ℝ)) (hq : ∀ x,HasDerivAt q (dq x) x)
    (b c : CellCoeffs)
    (bc : ∀ y : Icc (0:ℝ) 1,b y=(v+e*y.val-physicalKSHeightSlope φ hφ t (l+w*y.val))/w ∧
      c y=e/(2*w)) :
    let U := physicalKSHeightSlope φ hφ t
    let x := fun y : ℝ => l+w*y
    let β := fun y : ℝ => (v+e*y-U (x y))/w
    let P := cellMulC q p
    let D := cellMulC q dp+cellMulC dq p
    inner ℝ p (cellMultiplication b D+cellMultiplication c P) =
      roughCellPair (fun y => β y*dq y/2+deriv U (x y)/2*q y) p p := by
  intro U x β P D
  apply Eq.trans _ (reverse_actual_drift_flux φ hφ H t l w v e ht hw q dq hq)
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
  rw [clip] at B
  change (cellMultiplication b D) y=b (clipToInterval y)*D y at i
  change (cellMultiplication c P) y=c (clipToInterval y)*P y at j
  change P y=q y*p y at k
  change D y=(cellMulC q dp) y+(cellMulC dq p) y at d
  simp only [Real.inner_apply,a,Pi.add_apply,i,j,k,d,m,n,B,C,pv,dv]
  ring
end KS.Stability
