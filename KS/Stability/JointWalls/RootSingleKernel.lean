import KS.Stability.JointWalls.RootStaticIdentity
import KS.Stability.JointWalls.RootTerminalTest
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
private theorem root_left_time (s δ H : ℝ) : s+δ+H-H=s+δ := by ring
private theorem root_right_time (s δ H : ℝ) : s+δ+H-0=s+(δ+H) := by ring
noncomputable def jointWallRootTest (R : ℝ) (V : C(ℝ,ℝ)) : CellL2 :=
  let x : C(ℝ,ℝ) := ⟨fun y=> -3*R+6*R*y,by fun_prop⟩
  let χ : C(ℝ,ℝ) := ⟨physicalLinearizedHeightCutoff R,(physicalLinearizedHeightCutoff_smooth R).continuous⟩
  cellRestrict ((χ*V).comp x)
theorem joint_wall_root_test_ae (R : ℝ) (V : C(ℝ,ℝ)) :
    (jointWallRootTest R V : ℝ → ℝ) =ᵐ[cellMeasure] fun y=>
      physicalLinearizedHeightCutoff R (-3*R+6*R*y)*V (-3*R+6*R*y) :=
  cell_restrict_ae _
/-- A canonical finite root estimate controls the actual two fixed-kernel
KS endpoint tests. The adjoint terminal datum is chosen from the true
physical right endpoint before solving the backward equation. -/
theorem IsPhysicalLinearizedHeight.root_single_kernel (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0<s) (P₀ : H1) (P : C(TimeInterval T,H1)) (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P)
    (ρ : Schwartz) (hc : HasCompactSupport (ρ : ℝ → ℂ)) (realρ : ∀ y,(ρ y).im=0)
    (δ H : ℝ≥0) (hδ : 0<δ) (endt : δ+H≤T) (R : ℝ) (hR : 0<R) (u k K : ℝ) (hk : 1≤k) (hK : 0≤K) :
    let a := (s:ℝ)+(δ:ℝ)
    let κ := centeredLinearizedHeightKernel ρ
    let V := linearizedHeightRegularizedValue φ hφ s T P₀ P κ
    let t0 : TimeInterval T := ⟨δ,δ.property,(le_add_of_nonneg_right H.property).trans endt⟩
    let t1 : TimeInterval T := ⟨(δ:ℝ)+H,add_nonneg δ.property H.property,endt⟩
    let v := fun t : TimeInterval T => (⟨V ((s:ℝ)+t.val),(hP.regularizedValue_contDiff_four φ hφ s T P₀ P ρ hc t).continuous⟩ : C(ℝ,ℝ))
    let g := jointWallRootTest R (v t1)
    let p := jointWallRootTest R (v t0)
    (∀ t : TimeInterval H,∀ y : Icc (0:ℝ) 1, |physicalKSHeightSlope φ hφ (a+t.val) (-3*R+(6*R)*y.val)-u|≤k^3) →
    (∃ (M : ℝ) (W : ReverseClampedEvolution φ hφ a (affineWall H (-3*R) 0) (affineWall H (6*R) 0) 0 0 M g),
      ‖W.agePath (terminalTime H)‖≤K*‖g‖) →
    ∀ E : ℝ×ℝ → ℝ,Integrable (fun z=>(E z)^2) ((volume.restrict (Ioc a (a+H.val))).prod volume) →
      (∀ t∈Icc a (a+H.val),∀ x,E (t,x)=physicalLinearizedHeightCutoff R x*centeredLinearizedHeightDriftError ρ
        (physicalKSHeightSlope φ hφ t) (fun y=>((h1D1 (P (projIcc 0 T.val T.property (t-s)))) y).re) x+
        linearizedHeightCutoffSource (physicalLinearizedHeightCutoff R) (V t) (physicalKSHeightSlope φ hφ t) x) →
      Real.sqrt (6*R)*‖g‖≤K*(Real.sqrt (6*R)*‖p‖)+Real.sqrt (∫ z,(E z)^2 ∂((volume.restrict (Ioc a (a+H.val))).prod volume))*
        Real.sqrt (H.val*Real.exp (129*k^4*H.val)) := by
  intro a κ V t0 t1 v g p slope recv E hE trueE
  obtain ⟨M,W,cap⟩ := recv
  obtain ⟨Q,Z,qrep,zrep,bal⟩ := hP.root_static_identity φ hφ s T hs P₀ P ρ hc realρ δ H hδ endt R hR M g W
  let x := fun y : ℝ=> -3*R+6*R*y
  let τ := fun r : TimeInterval H=>a+H.val-r.val
  have t0e : (s:ℝ)+δ+H-(terminalTime H).val=(s:ℝ)+t0.val := root_left_time s.val δ.val H.val
  have t1e : (s:ℝ)+δ+H-(initialTime H).val=(s:ℝ)+t1.val := root_right_time s.val δ.val H.val
  have start : Q (initialTime H)=g := by
    apply Lp.ext
    have q0 := qrep (initialTime H)
    dsimp only at q0
    rw [t1e] at q0
    exact q0.trans (joint_wall_root_test_ae R (v t1)).symm
  have endq : Q (terminalTime H)=p := by
    apply Lp.ext
    have q1 := qrep (terminalTime H)
    dsimp only at q1
    rw [t0e] at q1
    exact q1.trans (joint_wall_root_test_ae R (v t0)).symm
  rw [start,endq] at bal
  apply joint_wall_root_terminal_test g p W (add_pos_of_pos_of_nonneg hs δ.property) (by linarith : 0<6*R) u k K hk hK slope cap E Z hE _ bal
  intro r
  have time : τ r∈Icc a (a+H.val) := by
    refine ⟨?_,sub_le_self _ r.property.1⟩
    change a≤a+H.val-r.val
    exact le_sub_iff_add_le.mpr (add_le_add (le_refl a) r.property.2)
  exact (zrep r).trans (Eventually.of_forall (fun y=>(trueE (τ r) time (x y)).symm))
end KS.Stability