import KS.Stability.JointWalls.RootClock
import KS.Stability.JointWalls.RootStaticForce
import KS.Stability.JointWalls.RootStaticTime
import KS.Stability.JointWalls.RootLinearBalance
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
private theorem root_age_clock (s δ H r : ℝ) : s+δ+(H-r)=s+δ+H-r := by ring
private theorem root_coeff_profile (C : CellCoeffs) (f : ℝ → ℝ)
    (same : ∀ y : Icc (0:ℝ) 1,C y=f y.val) :
    (coeffToCell C : ℝ → ℝ) =ᵐ[cellMeasure] f := by
  filter_upwards [coeff_to_cell_ae C,ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with y H hy
  rw [H]
  change C (projIcc 0 1 zero_le_one y)=f y
  simpa only [projIcc_of_mem zero_le_one ⟨hy.1.le,hy.2⟩] using same (⟨y,hy.1.le,hy.2⟩ : Icc (0:ℝ) 1)

set_option maxHeartbeats 270000 in
/-- The weak whole-line KS primitive tested against the actual finite-root
adjoint has precisely the two physical forcing errors, up to both ends of a
positive time window. The root is fixed in space throughout the window. -/
theorem IsPhysicalLinearizedHeight.root_static_identity (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0<s) (P₀ : H1) (P : C(TimeInterval T,H1)) (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P)
    (ρ : Schwartz) (hc : HasCompactSupport (ρ : ℝ → ℂ)) (realρ : ∀ y,(ρ y).im=0)
    (δ H : ℝ≥0) (hδ : 0<δ) (endt : δ+H≤T) (R : ℝ) (hR : 0<R) (M : ℝ) (g : CellL2)
    (W : ReverseClampedEvolution φ hφ ((s:ℝ)+δ) (affineWall H (-3*R) 0) (affineWall H (6*R) 0) 0 0 M g) :
    let τ := fun r : TimeInterval H => (s:ℝ)+(δ:ℝ)+(H:ℝ)-r.val
    let u := fun r : TimeInterval H => projIcc 0 T.val T.property (τ r-s)
    let x := fun y : ℝ => -3*R+6*R*y
    let χ := physicalLinearizedHeightCutoff R
    let κ := centeredLinearizedHeightKernel ρ
    let V := linearizedHeightRegularizedValue φ hφ s T P₀ P κ
    let θ := projIcc 0 H.val H.property
    ∃ Q Z : C(TimeInterval H,CellL2),
      (∀ r,(Q r : ℝ → ℝ) =ᵐ[cellMeasure] fun y=>χ (x y)*V (τ r) (x y)) ∧
      (∀ r,(Z r : ℝ → ℝ) =ᵐ[cellMeasure] fun y=>
        χ (x y)*centeredLinearizedHeightDriftError ρ (physicalKSHeightSlope φ hφ (τ r))
          (fun b=>((h1D1 (P (u r))) b).re) (x y)+
          linearizedHeightCutoffSource χ (V (τ r)) (physicalKSHeightSlope φ hφ (τ r)) (x y)) ∧
      inner ℝ (Q (initialTime H)) g-inner ℝ (Q (terminalTime H)) (W.agePath (terminalTime H))=
        ∫ r in (0:ℝ)..H.val,inner ℝ (Z (θ r)) (W.agePath (θ r)) := by
  intro τ u x χ κ V θ
  obtain ⟨B,C,BC,der⟩ := hP.root_static_time φ hφ s T hs P₀ P ρ hc realρ δ H hδ endt R hR
  obtain ⟨A,act⟩ := hP.root_static_force φ hφ s T hs P₀ P ρ hc δ H endt R hR
  let Q : C(TimeInterval H,CellL2) := ⟨fun r=>coeffToCell (B r),coeffToCell.continuous.comp B.continuous⟩
  let D : C(TimeInterval H,CellL2) := ⟨fun r=>coeffToCell (C r),coeffToCell.continuous.comp C.continuous⟩
  let f := fun (r : TimeInterval H) (y : ℝ) => χ (x y)*V (τ r) (x y)
  have cq (r : TimeInterval H) : (Q r : ℝ → ℝ) =ᵐ[cellMeasure] f r := by
    change (coeffToCell (B r) : ℝ → ℝ) =ᵐ[cellMeasure] f r
    exact root_coeff_profile (B r) (f r) (fun y=>(BC r y).1)
  have cd (r : TimeInterval H) : (D r : ℝ → ℝ) =ᵐ[cellMeasure] fun y=>
      -(χ (x y)*(linearizedHeightWeakRHS φ hφ s T P (κ (x y)) (τ r-s)).re) :=
    root_coeff_profile (C r) (fun y=> -(χ (x y)*(linearizedHeightWeakRHS φ hφ s T P (κ (x y)) (τ r-s)).re)) (fun y=>(BC r y).2)
  have cap : (δ:ℝ)+(H:ℝ)≤T := endt
  have vu (r : TimeInterval H) : (u r).val=τ r-s := by
    apply congrArg Subtype.val (projIcc_of_mem T.property _)
    exact (joint_wall_root_clock s.val δ.val H.val T.val r.val hs δ.property r.property.1 r.property.2 cap).2.2.2
  have pru (r : TimeInterval H) := hP.root_static_primal φ hφ s T hs P₀ P ρ hc realρ (u r) R hR
  have sv (r : TimeInterval H) : (s:ℝ)+(u r).val=τ r := by rw [vu];ring
  have spatial (r : TimeInterval H) : ClampedRep (Q r) (f r) ∧ ContDiff ℝ 4 (f r) := by
    obtain ⟨q,hq,sm,_⟩ := pru r
    rw [sv] at hq sm
    have same : q=Q r := Lp.ext (hq.2.2.2.2.2.symm.trans (cq r).symm)
    exact ⟨same ▸ hq,sm⟩
  have phys (r : TimeInterval H) : (s:ℝ)+δ+(timeReverse H r).val=τ r := by
    exact root_age_clock s.val δ.val H.val r.val
  have eq := joint_wall_root_linear_balance W Q D A (fun r=>f (θ r)) (fun r _=>(spatial (θ r)).1)
    (fun r _=>(spatial (θ r)).2) der (fun r _=>by
      have hh := act (θ r)
      simp only [affineWall,ContinuousMap.coe_mk,zero_mul,add_zero]
      change (A (θ r) : ℝ → ℝ) =ᵐ[cellMeasure] pulledPrimal (-3*R) (6*R) 0 0
        (physicalKSHeightSlope φ hφ ((s:ℝ)+δ+(timeReverse H (θ r)).val)) (f (θ r))
      rw [phys (θ r)]
      simpa only [f,χ,κ,V,x,τ,θ] using hh)
  let Z : C(TimeInterval H,CellL2) := ⟨fun r=> -(D r+A r),(D.continuous.add A.continuous).neg⟩
  refine ⟨Q,Z,cq,?_,?_⟩
  · intro r
    obtain ⟨_,_,_,pde⟩ := pru r
    dsimp only at pde
    rw [sv] at pde
    filter_upwards [Lp.coeFn_neg (D r+A r),Lp.coeFn_add (D r) (A r),cd r,act r] with y hn ha hd hA
    have H0 := pde y
    rw [vu] at H0
    change (-((D r)+(A r)) : CellL2) y=_
    rw [hn]
    simp only [Pi.neg_apply,ha,Pi.add_apply,hd,hA]
    linarith only [H0]
  · have H0 : (∫ r in (0:ℝ)..H.val,inner ℝ (Z (θ r)) (W.agePath (θ r)))=
        -(∫ r in (0:ℝ)..H.val,inner ℝ (D (θ r)+A (θ r)) (W.agePath (θ r))) := by
      rw [←intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro r _
      exact inner_neg_left (𝕜:=ℝ) (D (θ r)+A (θ r)) (W.agePath (θ r))
    rw [H0,←eq]
    abel
end KS.Stability