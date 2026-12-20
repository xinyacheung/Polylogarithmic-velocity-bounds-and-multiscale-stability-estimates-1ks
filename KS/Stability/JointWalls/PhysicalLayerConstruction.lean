import KS.Stability.Clamped.ReverseActualAncestorProtection
import KS.Stability.Estimates.HeightWeightUniformTime
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Construct the actual finite observation and its protection directly
from the true Galilean slope cap on the padded rectangle. The finite
physical time-derivative bound supplies regularity alone. The observer
has exactly the prescribed slope, age, power and frame. -/
theorem joint_wall_physical_layer_construction (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch a b c d h θ M : ℝ) (ha : 0<a) (hab : a≤b) (hcd : c≤d) (hh : 0<h) (hM : 0<M) :
    let l:=c-8*h*M
    let u:=d+8*h*M
    (∀ s∈Icc a b,∀ z∈Icc l u,|physicalKSGalileanVelocity φ hφ p epoch s z|≤M) →
    ∃ (j : PhysicalFiniteHeightLayer φ hφ) (P : ObservedAncestorProtection j),
      j.speed=p ∧ j.epoch=epoch ∧ j.a=a ∧ j.b=b ∧ j.u=l ∧ j.v=u ∧ j.age=h ∧ j.θ=θ ∧
      (j.L:ℝ)=M ∧ P.c=c ∧ P.d=d := by
  intro l u vel
  let H := physicalKSGalileanHeight φ hφ p epoch
  have lu : l≤u := by dsimp only [l,u];nlinarith only [hcd,mul_pos hh hM]
  obtain ⟨B,hB,lin⟩ := physicalKSHeightLinearTerm_uniform_bound φ hφ ha hab
  let K : ℝ≥0 := ⟨B+M^2/2,by positivity⟩
  let V : ℝ≥0 := ⟨M,hM.le⟩
  have space (s : ℝ) (hs : s∈Icc a b) (x : ℝ) (hx : x∈Icc l u) (y : ℝ) (hy : y∈Icc l u) :
      |H s x-H s y|≤(V:ℝ)*|x-y| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _=>(hasDerivAt_physicalKSGalileanHeight_space φ hφ p epoch s z (ha.trans_le hs.1)).hasDerivWithinAt)
      (fun z hz=>by change ‖physicalKSGalileanVelocity φ hφ p epoch s z‖≤M;rw [Real.norm_eq_abs];exact vel s hs z hz)
      (convex_Icc l u) hy hx
  have temporal (x : ℝ) (hx : x∈Icc l u) : LipschitzOnWith K (fun t=>H t x) (Icc a b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht s hs
    have slope (v : ℝ) (hv : v∈Icc a b) :
        ‖physicalKSHeightLinearTerm φ hφ v (x+p*(v-epoch))-(physicalKSGalileanVelocity φ hφ p epoch v x)^2/2‖≤(K:ℝ) := by
      have square := pow_le_pow_left₀ (abs_nonneg _) (vel v hv x hx) 2
      rw [sq_abs] at square
      rw [Real.norm_eq_abs]
      apply (abs_sub _ _).trans
      rw [abs_of_nonneg (by positivity : 0≤(physicalKSGalileanVelocity φ hφ p epoch v x)^2/2)]
      change _≤B+M^2/2
      linarith only [lin v hv (x+p*(v-epoch)),square]
    simpa only [Real.dist_eq,Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv=>(hasDerivAt_physicalKSGalileanHeight_time φ hφ p epoch (ha.trans_le hv.1) x).hasDerivWithinAt)
      slope (convex_Icc a b) hs ht
  let j : PhysicalFiniteHeightLayer φ hφ := ⟨p,epoch,a,b,l,u,h,θ,K,V,hab,lu,hh,temporal,space⟩
  have inside : Ioo c d⊆Ioo (l+4*h*M) (u-4*h*M) := by
    intro x hx
    dsimp only [l,u]
    constructor <;> nlinarith only [hx.1,hx.2,mul_pos hh hM]
  have feet (x : ℝ) (hx : x∈Ioo c d) (y : ℝ) (hy : |y-x|≤4*h*M) : y∈Icc (l+4*h*M) (u-4*h*M) := by
    rcases abs_le.mp hy with ⟨yl,yr⟩
    dsimp only [l,u]
    constructor <;> linarith only [yl,yr,hx.1,hx.2]
  obtain ⟨P,pc,pd⟩ := actual_ancestor_protection j c d ha hM inside feet
  exact ⟨j,P,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,pc,pd⟩
end KS.Stability