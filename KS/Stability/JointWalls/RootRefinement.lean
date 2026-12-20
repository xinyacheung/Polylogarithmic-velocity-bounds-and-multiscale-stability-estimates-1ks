import KS.Stability.JointWalls.RootGridPrice
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Every time mesh of the fixed physical box has canonical cells. Their
common derivative cap is only an existence parameter on the compact window. -/
theorem joint_wall_root_static_cells {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {a : ℝ} {H : ℝ≥0} (ha : 0<a) (l d : ℝ) (hd : 0<d) {n : ℕ}
    (j : Fin (n+1) → TimeInterval H) (T : Fin n → ℝ≥0)
    (clock : ∀ i,(j i.castSucc).val+(T i).val=(j i.succ).val) :
    ∃ (M : ℝ) (U : (i : Fin n) → CanonicalWallCell φ hφ (a+(j i.castSucc).val) (T i) M),
      ∀ i,(U i).l=l ∧ (U i).d=d ∧ (U i).v=0 ∧ (U i).e=0 := by
  obtain ⟨L,lip⟩ := physicalKSHeightSlope_uniform_lipschitz φ hφ (t₀:=a) (t₁:=a+H.val) ha (le_add_of_nonneg_right H.property)
  have cell (i : Fin n) := joint_wall_canonical_cell φ hφ (a+(j i.castSucc).val) (T i) l d 0 0 L
    (add_pos_of_pos_of_nonneg ha (j i.castSucc).property.1)
    (fun t=>by simpa only [affineWall,ContinuousMap.coe_mk,zero_mul,add_zero] using hd)
    (by
      intro t y hy
      have within : (j i.castSucc).val+t.val≤H.val :=
        (add_le_add (le_refl _) t.property.2).trans ((clock i).le.trans (j i.succ).property.2)
      have bound : a+(j i.castSucc).val+t.val∈Icc a (a+H.val) := by
        rw [add_assoc]
        exact ⟨le_add_of_nonneg_right (add_nonneg (j i.castSucc).property.1 t.property.1),add_le_add (le_refl a) within⟩
      apply (le_abs_self _).trans
      simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (x₀:=_) (lip _ bound))
  choose U hU using cell
  exact ⟨L,U,hU⟩

/-- A price established on one temporal refinement holds identically on
every other temporal refinement of the same physical clamped box. -/
theorem JointWallRootGridPrice.every_grid {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {a R K : ℝ} {H : ℝ≥0} (price : JointWallRootGridPrice φ hφ a H R K) (ha : 0<a) (hR : 0<R)
    {n : ℕ} (j : Fin (n+1) → TimeInterval H) (T : Fin n → ℝ≥0)
    (start : j 0=initialTime H) (last : j (Fin.last n)=terminalTime H)
    (clock : ∀ i,(j i.castSucc).val+(T i).val=(j i.succ).val) (M : ℝ)
    (U : (i : Fin n) → CanonicalWallCell φ hφ (a+(j i.castSucc).val) (T i) M)
    (static : ∀ i,(U i).l= -3*R ∧ (U i).d=6*R ∧ (U i).v=0 ∧ (U i).e=0) :
    ‖wallForwardNodes (fun i=>(U i).S) (Fin.last n)‖≤K := by
  obtain ⟨q,z,J,M',V,start',last',clock',static',cap⟩ := price
  obtain ⟨L,lip⟩ := physicalKSHeightSlope_uniform_lipschitz φ hφ (t₀:=a) (t₁:=a+H.val) ha (le_add_of_nonneg_right H.property)
  have hd : 0<6*R := mul_pos (by norm_num) hR
  let A := affineWall H (-3*R) 0
  let D := affineWall H (6*R) 0
  have wid (z : TimeInterval H) : 0<D z := by simpa [D,affineWall] using hd
  have same : wallForwardNodes (fun i=>(U i).S) (Fin.last n)=wallForwardNodes (fun i=>(V i).S) (Fin.last q) := by
    apply ContinuousLinearMap.ext
    intro f
    obtain ⟨W⟩ := actual_clamped_energy_solution φ hφ a ha A D wid 0 0 L (by
      intro t y hy
      apply (le_abs_self _).trans
      simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (x₀:=_) (lip (a+t.val)
        ⟨le_add_of_nonneg_right t.property.1,add_le_add (le_refl a) t.property.2⟩)) f
    exact (joint_wall_root_static_grid ha hd j T start last clock M U static f W).symm.trans
      (joint_wall_root_static_grid ha hd z J start' last' clock' M' V static' f W)
  rwa [same]
end KS.Stability