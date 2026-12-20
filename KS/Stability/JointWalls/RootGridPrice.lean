import KS.Stability.JointWalls.RootStaticGridAdjoint
import KS.Stability.PhysicalSpace.WindowMass
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The only price here is the norm of the actual chronological product
on a fixed clamped root. The grid and its cells may depend on the box. -/
def JointWallRootGridPrice (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (a : ℝ) (H : ℝ≥0) (R K : ℝ) : Prop :=
  ∃ (N : ℕ) (j : Fin (N+1) → TimeInterval H) (T : Fin N → ℝ≥0) (M : ℝ)
    (U : (i : Fin N) → CanonicalWallCell φ hφ (a+(j i.castSucc).val) (T i) M),
    j 0=initialTime H ∧ j (Fin.last N)=terminalTime H ∧
    (∀ i,(j i.castSucc).val+(T i).val=(j i.succ).val) ∧
    (∀ i,(U i).l= -3*R ∧ (U i).d=6*R ∧ (U i).v=0 ∧ (U i).e=0) ∧
    ‖wallForwardNodes (fun i=>(U i).S) (Fin.last N)‖≤K

theorem JointWallRootGridPrice.receiver {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {a : ℝ} {H : ℝ≥0} {R K : ℝ} (price : JointWallRootGridPrice φ hφ a H R K) (ha : 0<a) (hR : 0<R)
    (g : CellL2) : ∃ (M : ℝ) (V : ReverseClampedEvolution φ hφ a
      (affineWall H (-3*R) 0) (affineWall H (6*R) 0) 0 0 M g),‖V.agePath (terminalTime H)‖≤K*‖g‖ := by
  obtain ⟨N,j,T,N₀,U,start,last,clock,static,cap⟩ := price
  obtain ⟨L,lip⟩ := physicalKSHeightSlope_uniform_lipschitz φ hφ (t₀:=a) (t₁:=a+H.val) ha (le_add_of_nonneg_right H.property)
  have dx (t : TimeInterval H) (x : ℝ) : deriv (physicalKSHeightSlope φ hφ (a+t.val)) x≤L := by
    apply (le_abs_self _).trans
    simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (x₀:=x)
      (lip (a+t.val) ⟨le_add_of_nonneg_right t.property.1,add_le_add (le_refl a) t.property.2⟩)
  have wid (z : TimeInterval H) : 0<affineWall H (6*R) 0 z := by simpa [affineWall] using mul_pos (by norm_num : (0:ℝ)<6) hR
  obtain ⟨V⟩ := reverse_affine_clamped_evolution (T:=H) φ hφ a ha (-3*R) (6*R) 0 0 L wid (fun t y _=>dx t _) g
  refine ⟨L,V,?_⟩
  have act := joint_wall_root_static_grid_adjoint ha (by linarith : 0<6*R) j T start last clock N₀ U static (fun t y _=>dx t _) g V
  rw [act]
  let S := wallForwardNodes (fun i=>(U i).S) (Fin.last N)
  exact (S.adjoint.le_opNorm g).trans (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.adjoint.norm_map S).le.trans cap) (norm_nonneg _))
end KS.Stability