import KS.Stability.Reverse.JointLocalParentGrid
import KS.Stability.Reverse.JointLocalParentHeight
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- A single finite parent grid, restricted to every observation time.
No new paths or initial labels are selected on a subwindow. -/
theorem reverse_joint_local_physical_macro_grid (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch s a b L R o step : ℝ)
    {r h S : ℝ} (rp : 0<r) (small : r^2≤1) (hp : 0<h) (Sp : 0<S) (ab : a≤b) (past : 0<s-4*r^4) :
    let M := (r^3)⁻¹
    let H := fun τ => physicalKSGalileanHeight φ hφ p epoch (s+τ)
    (∀ τ∈Icc (s-4*r^4) (s+S),∀ x∈Icc (a-8*r) (b+8*r),
      |physicalKSGalileanVelocity φ hφ p epoch τ x|≤M) →
    Icc (L-M*S) (R+M*S)⊆Icc a b →
    ∃ Z : ℤ→ℝ→ℝ,∀ T∈Ioc 0 S,∀ i : ℤ,o+i*step∈Icc L R →
      Z i 0=o+i*step ∧ AbsolutelyContinuousOnInterval (Z i) 0 T ∧
        (∀ τ∈Icc 0 T,∀ u∈Icc 0 T,|Z i τ-Z i u|≤M*|τ-u|) ∧ actualFiniteMarkerVelocity H a b h T (Z i) := by
  intro M H cap belt
  obtain ⟨hc,lip⟩ := reverse_joint_local_parent_height φ hφ p epoch rp small past cap
  have mp : 0≤M := by dsimp only [M]; positivity
  obtain ⟨Z,grid⟩ := reverse_joint_local_parent_grid H (o:=o) (s:=step) ab hp Sp mp belt hc lip
  refine ⟨Z,?_⟩
  intro T hT i hi
  obtain ⟨base,ac,distance,vel⟩ := grid i hi
  have sub : Icc 0 T⊆Icc 0 S := Icc_subset_Icc le_rfl hT.2
  refine ⟨base,?_,fun τ hτ u hu => distance τ (sub hτ) u (sub hu),?_⟩
  · apply ac.mono; rwa [uIcc_of_le hT.1.le,uIcc_of_le Sp.le]
  · filter_upwards [vel] with τ hit hτ; exact hit (sub hτ)

end KS.Stability
