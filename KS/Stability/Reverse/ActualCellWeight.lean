import KS.Stability.Clamped.ReverseActualAncestorWeight
import KS.Stability.Clamped.ReverseAncestorPhysical
import KS.Stability.Clamped.ReverseLocalRoughMultiplier
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem reverse_actual_cell_weight {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
     (t l w : ℝ) (ht : 0<t) (hw : 0<w)
    (htI : ∀ i,t∈Icc (j i).a (j i).b)
    (hBuf : ∀ i x,x∈Icc l (l+w) →
      x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) :
    ∃ B A : C(ℝ,ℝ), (∀ y∈Icc (0:ℝ) 1,B y=∑ i,(j i).observe 0 0 (l+w*y) t) ∧
      (∀ y,HasDerivAt B (A y) y) ∧ ∃ K : ℝ≥0,LipschitzWith K A := by
  obtain ⟨b,hb,hbD,_,K,hA⟩ := actual_finite_ancestor_common_extension j 0 0 t l (l+w)
    ht (lt_add_of_pos_right _ hw) htI hBuf
  let B := ancestorPhysical b l w
  let A : C(ℝ,ℝ) := ⟨fun y => w*deriv b (l+w*y), continuous_const.mul (hA.continuous.comp
    (continuous_const.add (continuous_const.mul continuous_id)))⟩
  have hd (y : ℝ) : HasDerivAt B (A y) y := by
    have X : HasDerivAt (fun z : ℝ => l+w*z) w y := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id y).const_mul w).const_add l
    change HasDerivAt ((b : ℝ → ℝ) ∘ fun z => l+w*z) (w*deriv b (l+w*y)) y
    rw [mul_comm w (deriv b (l+w*y))]
    exact (hbD (l+w*y)).hasDerivAt.comp y X
  let W : ℝ≥0 := ⟨w,hw.le⟩
  have L : LipschitzWith (W*(K*W)) A := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hA.dist_le_mul (l+w*x) (l+w*y)
    rw [Real.dist_eq,Real.dist_eq,show l+w*x-(l+w*y)=w*(x-y) by ring,abs_mul,abs_of_pos hw] at h
    change dist (w*deriv b (l+w*x)) (w*deriv b (l+w*y))≤_
    rw [Real.dist_eq,←mul_sub,abs_mul,abs_of_pos hw,Real.dist_eq]
    change w*_≤(w*(↑K*w))*|x-y|
    nlinarith only [mul_le_mul_of_nonneg_left h hw.le]
  refine ⟨B,A,?_,hd,_,L⟩
  intro y hy
  exact hb (show l+w*y∈Icc l (l+w) from ⟨by linarith [mul_nonneg hw.le hy.1],by linarith [mul_le_mul_of_nonneg_left hy.2 hw.le]⟩)

end KS.Stability
