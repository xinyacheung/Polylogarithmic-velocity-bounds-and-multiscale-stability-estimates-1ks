import KS.Stability.Estimates.MovingChildJetDissipation
import KS.Stability.Estimates.PiecewisePhysicalDissipation
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- Actual jet integrals of the SAME leaf trajectories, with their actual
intermediate data identified. The join adds integrals, not endpoint prices. -/
inductive PhysicalChildJetIntegral (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (M : ℝ) (L R : ℝ → ℝ) : ℝ → ℝ → CellL2 → CellL2 → ℝ → Prop
  | leaf {a : ℝ} (T : ℝ≥0) (l w v e : ℝ) (f : CellL2)
      (W : ClampedEvolution φ hφ a (affineWall T l v) (affineWall T w e) v e M f)
      (hl : ∀ t : TimeInterval T,affineWall T l v t=L (a+t.val))
      (hw : ∀ t : TimeInterval T,affineWall T w e t=R (a+t.val)-L (a+t.val)) :
      PhysicalChildJetIntegral φ hφ M L R a (a+T.val) f (W.path (terminalTime T))
        (∫ r,(childJetNorm (affineWall T w e (projIcc 0 T.val T.property r))
          (W.path (projIcc 0 T.val T.property r)) (cellVolterra (W.curvature r)) (W.curvature r))^2
          ∂timeMeasure T)
  | join {a c b : ℝ} {f g h : CellL2} {I J : ℝ} :
      PhysicalChildJetIntegral φ hφ M L R a c f g I →
      PhysicalChildJetIntegral φ hφ M L R c b g h J →
      PhysicalChildJetIntegral φ hφ M L R a b f h (I+J)

theorem PhysicalDissipation.ordered {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {M o u κ k a b I : ℝ} {L R : ℝ → ℝ} {f g : CellL2}
    (H : PhysicalDissipation φ hφ M L R o u κ k a b f g I) : a≤b := by
  induction H with
  | leaf T l w v e f W hl hw => exact le_add_of_nonneg_right T.property
  | join H J IH JH => exact IH.trans JH

/-- Extract the actual child graph from an existing untilted physical
dissipation witness. No leaf endpoint or leaf propagation rate is used. -/
theorem piecewise_child_jets_of_dissipation
    {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {M o u k a b I : ℝ} {L R : ℝ → ℝ} {f g : CellL2}
    (H : PhysicalDissipation φ hφ M L R o u 0 k a b f g I)
    (hk : 1≤k) (hp : ∀ t∈Icc a b,L t<R t) :
    ∃ J : ℝ,PhysicalChildJetIntegral φ hφ M L R a b f g J ∧ 0≤J ∧ J≤39*I := by
  revert hp
  induction H with
  | @leaf a T l w v e f W hl hw =>
    intro hp
    have hd (t : TimeInterval T) : 0<affineWall T w e t := by
      rw [hw]
      apply sub_pos.mpr
      have ht : (t.val : ℝ)≤T.val := t.property.2
      exact hp (a+t.val) ⟨le_add_of_nonneg_right t.property.1,add_le_add le_rfl ht⟩
    let θ := projIcc 0 T.val T.property
    let X := fun r => childJetNorm (affineWall T w e (θ r))
      (W.path (θ r)) (cellVolterra (W.curvature r)) (W.curvature r)
    let J := ∫ r,(X r)^2 ∂timeMeasure T
    have zero (r : ℝ) : affineTiltState W 0 0 0 0 r=W.path (θ r) ∧
        affineTiltCurvature W 0 0 0 0 r=W.curvature r := by
      have H := affine_tilt_factor W 0 0 0 0 r
      simpa only [zero_mul,mul_zero,zero_add,add_zero,Real.exp_zero,one_smul,cell_exp_zero,
        zero_pow (by decide : (2:ℕ)≠0),zero_smul] using H
    refine ⟨J,PhysicalChildJetIntegral.leaf T l w v e f W hl hw,
      integral_nonneg (fun _ => sq_nonneg _),?_⟩
    have G := (moving_child_jet_dissipation W hd k hk).2
    change J≤_ at G
    simpa only [zero_mul,zero,intervalIntegral.integral_of_le T.property] using G
  | @join a c b f g h I J H K IH JH =>
    intro hp
    obtain ⟨A,hA,hA0,hAI⟩ := IH (fun t ht => hp t ⟨ht.1,ht.2.trans K.ordered⟩)
    obtain ⟨B,hB,hB0,hBJ⟩ := JH (fun t ht => hp t ⟨H.ordered.trans ht.1,ht.2⟩)
    exact ⟨A+B,PhysicalChildJetIntegral.join hA hB,add_nonneg hA0 hB0,by linarith⟩

end KS.Stability
