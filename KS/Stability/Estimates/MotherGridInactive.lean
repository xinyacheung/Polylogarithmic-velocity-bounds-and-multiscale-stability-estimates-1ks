import KS.Stability.PhysicalSpace.ActualMotherWindowSchur

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct Function
namespace KS.Stability

/-- Cells with positive-length intersection with the mother interior.
In particular an isolated grid point at the right wall is not active. -/
noncomputable def motherGridIndices (left d o L : ℝ) : Finset ℤ :=
  (Finset.Icc ⌊(left-o)/L⌋ ⌊(left+d-o)/L⌋).filter
    (fun j => o+(j:ℝ)*L<left+d ∧ left<o+((j:ℝ)+1)*L)

theorem mother_active_grid_cover (left d o L : ℝ) (hd : 0<d) (hL : 0<L) :
    Pairwise (Disjoint on motherGridCell left d o L) ∧
      (∀ᵐ x ∂cellMeasure,∃ j∈motherGridIndices left d o L,
        x∈motherGridCell left d o L j) := by
  classical
  obtain ⟨Hdisj,Hcover⟩ := mother_grid_finite_partition left d o L hd hL
  refine ⟨Hdisj,?_⟩
  have hopen : ∀ᵐ x ∂cellMeasure,x∈Ioo (0:ℝ) 1 := by
    dsimp only [cellMeasure]
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [Hcover,hopen] with x hx hxi
  obtain ⟨j,hj,hxj⟩ := hx
  refine ⟨j,Finset.mem_filter.mpr ⟨hj,?_⟩,hxj⟩
  change o+(j:ℝ)*L≤left+d*x ∧ left+d*x<o+((j:ℝ)+1)*L at hxj
  constructor
  · nlinarith only [hxj.1,mul_lt_mul_of_pos_left hxi.2 hd]
  · nlinarith only [hxj.2,mul_pos hd hxi.1]

theorem mother_grid_inactive_ae (left d o L : ℝ) (hd : 0<d) (hL : 0<L)
    (i : ℤ) (hi : i∉motherGridIndices left d o L) :
    ∀ᵐ x ∂cellMeasure,x∉motherGridCell left d o L i := by
  obtain ⟨Hdisj,Hcover⟩ := mother_active_grid_cover left d o L hd hL
  filter_upwards [Hcover] with x hx
  obtain ⟨j,hj,hxj⟩ := hx
  have hij : i≠j := by
    intro he
    subst j
    exact hi hj
  exact fun hxi => Set.disjoint_left.mp (Hdisj hij) hxi hxj

theorem mother_grid_inactive_block (left d o L : ℝ) (hd : 0<d) (hL : 0<L)
    (i : ℤ) (hi : i∉motherGridIndices left d o L) (p : CellL2) :
    cellBlock (motherGridCell left d o L i)
      (mother_grid_cell_measurable ..) p=0 := by
  apply Lp.ext
  filter_upwards [cell_block_ae (motherGridCell left d o L i)
    (mother_grid_cell_measurable ..) p,
    mother_grid_inactive_ae left d o L hd hL i hi,Lp.coeFn_zero ℝ 2 cellMeasure] with x hx hn hz
  rw [hx,Set.indicator_of_notMem hn,hz]
  rfl

theorem mother_grid_inactive_supported (left d o L : ℝ) (hd : 0<d) (hL : 0<L)
    (i : ℤ) (hi : i∉motherGridIndices left d o L) (p : CellL2)
    (hp : ∀ᵐ x ∂cellMeasure,x∉motherGridCell left d o L i → p x=0) : p=0 := by
  apply Lp.ext
  filter_upwards [mother_grid_inactive_ae left d o L hd hL i hi,hp,Lp.coeFn_zero ℝ 2 cellMeasure]
    with x hx hh hz
  exact (hh hx).trans hz.symm

/-- Actual near receipts are required only on the finite clipped grid.
Empty cells are eliminated using the same canonical linear evolution. -/
theorem actual_mother_active_canonical_schur
    {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s left d v M : ℝ} (hs : 0<s) (hd : 0<d)
    (hM : ∀ t : TimeInterval T,∀ y∈Icc (0:ℝ) 1,
      deriv (physicalKSHeightSlope φ hφ (s+t.val)) (affineWall T left v t+d*y)≤M)
    (κ k o L B C : ℝ) (hκ : 0≤κ) (hκk : κ≤k) (hk : 1≤k) (hL : 0<L)
    (hB : 0≤B) (hC : 0≤C)
    (hU : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      |physicalKSHeightSlope φ hφ (s+t.val)
        (affineWall T left v t+d*y.val)-v|≤k^3)
    (hgap : 129*k^4*T.val/2+Real.log 2≤κ*L)
    (near : ∀ i j : ℤ,i∈motherGridIndices left d o L →
      j∈motherGridIndices left d o L → (i-j).natAbs≤1 → ∀ p : CellL2,
      ∀ W : ClampedEvolution φ hφ s (affineWall T left v)
        (ContinuousMap.const (TimeInterval T) d) v 0 M p,
      (∀ᵐ x ∂cellMeasure,x∉motherGridCell left d o L j → p x=0) →
      ‖cellBlock (motherGridCell left d o L i) (mother_grid_cell_measurable ..)
        (W.path ⟨T.val,⟨T.property,le_rfl⟩⟩)‖≤(Real.exp B+C)*‖p‖) :
    ∃ S : TimeInterval T → CellL2 →L[ℝ] CellL2,
      (∀ p (W : ClampedEvolution φ hφ s (affineWall T left v)
        (ContinuousMap.const (TimeInterval T) d) v 0 M p) t,S t p=W.path t) ∧
      ‖S ⟨T.val,⟨T.property,le_rfl⟩⟩‖≤(9+3*C)*Real.exp B := by
  classical
  obtain ⟨S,HS,_⟩ := canonical_clamped_propagator φ hφ s hs (affineWall T left v)
    (ContinuousMap.const (TimeInterval T) d) (fun _ => hd) v 0 M hM
  refine ⟨S,HS,?_⟩
  apply actual_mother_window_schur hs hd hM κ k o L B C hκ hκk hk hL hB hC hU hgap
    (S ⟨T.val,⟨T.property,le_rfl⟩⟩) (fun p W => HS p W _)
  intro i j hij p hp
  by_cases hi : i∈motherGridIndices left d o L
  · by_cases hj : j∈motherGridIndices left d o L
    · obtain ⟨W⟩ := actual_clamped_energy_solution φ hφ s hs (affineWall T left v)
        (ContinuousMap.const (TimeInterval T) d) (fun _ => hd) v 0 M hM p
      rw [HS p W]
      exact near i j hi hj hij p W hp
    · have hp0 := mother_grid_inactive_supported left d o L hd hL j hj p hp
      subst p
      simp only [map_zero,norm_zero,mul_zero]
      simpa only [norm_zero] using mother_grid_block_norm left d o L i (0 : CellL2)
  · rw [mother_grid_inactive_block left d o L hd hL i hi,norm_zero]
    positivity

end KS.Stability
