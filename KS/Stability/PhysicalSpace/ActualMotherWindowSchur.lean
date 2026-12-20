import KS.Stability.Estimates.MotherGridSchur
import KS.Stability.Estimates.CanonicalClampedPropagator

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
  {s left d v M : ℝ}

/-- Raw price form: the near price N can be the native child price plus
the already proved absolute comparison error. -/
theorem actual_mother_window_schur_raw
    (hs : 0<s) (hd : 0<d)
    (hM : ∀ t : TimeInterval T,∀ y∈Icc (0:ℝ) 1,
      deriv (physicalKSHeightSlope φ hφ (s+t.val)) (affineWall T left v t+d*y)≤M)
    (κ k o L N : ℝ) (hκ : 0≤κ) (hκk : κ≤k) (hk : 1≤k) (hL : 0<L) (hN : 0≤N)
    (hU : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      |physicalKSHeightSlope φ hφ (s+t.val)
        (affineWall T left v t+d*y.val)-v|≤k^3)
    (hgap : 129*k^4*T.val/2+Real.log 2≤κ*L)
    (S : CellL2 →L[ℝ] CellL2)
    (hS : ∀ p (W : ClampedEvolution φ hφ s (affineWall T left v)
      (ContinuousMap.const (TimeInterval T) d) v 0 M p),
      S p=W.path ⟨T.val,⟨T.property,le_rfl⟩⟩)
    (near : ∀ i j : ℤ,(i-j).natAbs≤1 → ∀ p : CellL2,
      (∀ᵐ x ∂cellMeasure,x∉motherGridCell left d o L j → p x=0) →
      ‖cellBlock (motherGridCell left d o L i) (mother_grid_cell_measurable ..) (S p)‖≤N*‖p‖) :
    ‖S‖≤3*N+6 := by
  apply mother_grid_single_schur_raw left d o L hd hL S N hN near
  intro i j hfar p hp
  obtain ⟨W⟩ := actual_clamped_energy_solution φ hφ s hs (affineWall T left v)
    (ContinuousMap.const (TimeInterval T) d) (fun _ => hd) v 0 M hM p
  rw [hS p W]
  exact actual_mother_far_cells W hs hd κ k hκ hκk hk hU o L hgap i j hfar hp

/-- Single-window Schur for the SAME canonical mother endpoint.  The near
receipt is the explicit remaining input. The far receipt is constructed
from true clamped solutions, not assumed as an operator estimate. -/
theorem actual_mother_window_schur
    (hs : 0<s) (hd : 0<d)
    (hM : ∀ t : TimeInterval T,∀ y∈Icc (0:ℝ) 1,
      deriv (physicalKSHeightSlope φ hφ (s+t.val)) (affineWall T left v t+d*y)≤M)
    (κ k o L B C : ℝ) (hκ : 0≤κ) (hκk : κ≤k) (hk : 1≤k) (hL : 0<L)
    (hB : 0≤B) (hC : 0≤C)
    (hU : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      |physicalKSHeightSlope φ hφ (s+t.val)
        (affineWall T left v t+d*y.val)-v|≤k^3)
    (hgap : 129*k^4*T.val/2+Real.log 2≤κ*L)
    (S : CellL2 →L[ℝ] CellL2)
    (hS : ∀ p (W : ClampedEvolution φ hφ s (affineWall T left v)
      (ContinuousMap.const (TimeInterval T) d) v 0 M p),
      S p=W.path ⟨T.val,⟨T.property,le_rfl⟩⟩)
    (near : ∀ i j : ℤ,(i-j).natAbs≤1 → ∀ p : CellL2,
      (∀ᵐ x ∂cellMeasure,x∉motherGridCell left d o L j → p x=0) →
      ‖cellBlock (motherGridCell left d o L i) (mother_grid_cell_measurable ..) (S p)‖≤
        (Real.exp B+C)*‖p‖) :
    ‖S‖≤(9+3*C)*Real.exp B := by
  apply mother_grid_single_schur left d o L hd hL S B C hB hC near
  intro i j hfar p hp
  obtain ⟨W⟩ := actual_clamped_energy_solution φ hφ s hs (affineWall T left v)
    (ContinuousMap.const (TimeInterval T) d) (fun _ => hd) v 0 M hM p
  rw [hS p W]
  exact actual_mother_far_cells W hs hd κ k hκ hκk hk hU o L hgap i j hfar hp

/-- The near input is stated on actual physical mother solutions. Existence
and uniqueness supply the canonical family; no independently chosen matrix
or propagation operator enters the final bound. -/
theorem actual_mother_canonical_schur
    (hs : 0<s) (hd : 0<d)
    (hM : ∀ t : TimeInterval T,∀ y∈Icc (0:ℝ) 1,
      deriv (physicalKSHeightSlope φ hφ (s+t.val)) (affineWall T left v t+d*y)≤M)
    (κ k o L B C : ℝ) (hκ : 0≤κ) (hκk : κ≤k) (hk : 1≤k) (hL : 0<L)
    (hB : 0≤B) (hC : 0≤C)
    (hU : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      |physicalKSHeightSlope φ hφ (s+t.val)
        (affineWall T left v t+d*y.val)-v|≤k^3)
    (hgap : 129*k^4*T.val/2+Real.log 2≤κ*L)
    (near : ∀ i j : ℤ,(i-j).natAbs≤1 → ∀ p : CellL2,
      ∀ W : ClampedEvolution φ hφ s (affineWall T left v)
        (ContinuousMap.const (TimeInterval T) d) v 0 M p,
      (∀ᵐ x ∂cellMeasure,x∉motherGridCell left d o L j → p x=0) →
      ‖cellBlock (motherGridCell left d o L i) (mother_grid_cell_measurable ..)
        (W.path ⟨T.val,⟨T.property,le_rfl⟩⟩)‖≤(Real.exp B+C)*‖p‖) :
    ∃ S : TimeInterval T → CellL2 →L[ℝ] CellL2,
      (∀ p (W : ClampedEvolution φ hφ s (affineWall T left v)
        (ContinuousMap.const (TimeInterval T) d) v 0 M p) t,S t p=W.path t) ∧
      ‖S ⟨T.val,⟨T.property,le_rfl⟩⟩‖≤(9+3*C)*Real.exp B := by
  obtain ⟨S,HS,_⟩ := canonical_clamped_propagator φ hφ s hs (affineWall T left v)
    (ContinuousMap.const (TimeInterval T) d) (fun _ => hd) v 0 M hM
  refine ⟨S,HS,?_⟩
  apply actual_mother_window_schur hs hd hM κ k o L B C hκ hκk hk hL hB hC hU hgap
    (S ⟨T.val,⟨T.property,le_rfl⟩⟩) (fun p W => HS p W _)
  intro i j hij p hp
  obtain ⟨W⟩ := actual_clamped_energy_solution φ hφ s hs (affineWall T left v)
    (ContinuousMap.const (TimeInterval T) d) (fun _ => hd) v 0 M hM p
  rw [HS p W]
  exact near i j hij p W hp

theorem single_schur_log_price (B C : ℝ) (hC : 0≤C) :
    (9+3*C)*Real.exp B=Real.exp (B+Real.log (9+3*C)) := by
  rw [Real.exp_add,Real.exp_log (by positivity : 0<9+3*C)]
  ring

end KS.Stability
