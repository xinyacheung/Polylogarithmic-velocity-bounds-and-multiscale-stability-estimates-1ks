import KS.Stability.Reverse.MaterialSliceIntegrable
import KS.Stability.PhysicalSpace.ActualReceivingDeepGeometryReserve
open Set MeasureTheory SchwartzMap
open scoped ENNReal NNReal
namespace KS.Stability

/-- Spending the receiving layer once on an actual deep cell retains
the entire geometry of the older layers and the curvature reserve. -/
theorem reverse_joint_matched_cell_geometry {n : ℕ} {φ : H1} {hφ}
    (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) {t V α κ l u : ℝ} (vp : 0<V)
    (ht : ∀ i,t∈Icc (j i).a (j i).b) (lu : l≤u)
    (last : ((j (Fin.last n)).L:ℝ)=V) (θ : (j (Fin.last n)).θ=V^(-2/3-α))
    (Y full : ℝ → ℝ) (N : MemLp Y 2 volume)
    (deep : ∀ x∈Icc l u,Y x≠0 → (j (Fin.last n)).age*V^(2-κ)/2≤(j (Fin.last n)).bareObservation 0 0 t x) :
    let G := fun x => ∑ i,(j i).θ/2*((j i).observedGeometry 0 0 t x)
    let G₀ := fun x => (j (Fin.last n)).θ/2*((j (Fin.last n)).observedGeometry 0 0 t x)
    let Δ := fun x => ∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
    let raw := fun x => full x+(G x+Δ x/16)*(Y x)^2
    let left := fun x => full x+(G x-G₀ x+Δ x/16)*(Y x)^2
    IntervalIntegrable raw volume l u → IntervalIntegrable left volume l u ∧
      (∫ x in l..u,left x)+(V^(4/3-α-2*κ)/64)*(∫ x in l..u,(Y x)^2)≤∫ x in l..u,raw x := by
  intro G G₀ Δ raw left ir
  obtain ⟨_,i₀,_⟩ := reverse_material_slice_integrable j t (Fin.last n) ht Y N
  let price := V^(4/3-α-2*κ)/64
  let gg := fun x => G₀ x*(Y x)^2
  have ig : IntervalIntegrable gg volume l u := i₀.intervalIntegrable
  have lb : price*(∫ x in l..u,(Y x)^2) ≤ ∫ x in l..u,gg x := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on lu (N.integrable_sq.intervalIntegrable.const_mul price) ig
    intro x hx
    by_cases zero : Y x=0
    · simp [gg,zero]
    · exact mul_le_mul_of_nonneg_right (actual_receiving_deep_geometry_reserve (j (Fin.last n)) 0 0 t x V α κ vp last θ (deep x hx zero)) (sq_nonneg _)
  have ex (x : ℝ) : left x=raw x-gg x := by dsimp only [left,raw,gg];ring
  refine ⟨(ir.sub ig).congr_uIoo (fun x _ => (ex x).symm),?_⟩
  simp_rw [ex]
  rw [intervalIntegral.integral_sub ir ig]
  dsimp only [price] at lb
  linarith only [lb]
end KS.Stability


