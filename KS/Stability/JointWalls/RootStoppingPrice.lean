import KS.Stability.JointWalls.RootGridPrice
import KS.Stability.JointWalls.PhysicalRootExit
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The native one-off entrance and stopped-history bounds act on
complementary slices of the same static root, so their product is the
operator required by the true whole-line transfer. -/
theorem joint_wall_root_stopping_price (A σ d α κ ct r rough entrance p : ℝ)
    (hA : 0≤A) (hd : 0≤d) (hα : 0≤α) (hκ : 0≤κ) (hct : 0≤ct) (hr : 0≤r)
    (hq : 0≤rough) (he : 0≤entrance) (hp : 0≤p) :
    ∃ B Γ : ℝ,0≤B ∧ 0≤Γ ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (a : ℝ) (H : ℝ≥0) (R final M τ : ℝ) {N : ℕ} (j : Fin (N+1) → TimeInterval H) (T : Fin N → ℝ≥0)
    (N₀ : ℝ) (U : (i : Fin N) → CanonicalWallCell φ hφ (a+(j i.castSucc).val) (T i) N₀) (cut : Fin (N+1)),
    let S := fun i=>(U i).S
    j 0=initialTime H → j (Fin.last N)=terminalTime H → (∀ i,(j i.castSucc).val+(T i).val=(j i.succ).val) →
    (∀ i,(U i).l= -3*R ∧ (U i).d=6*R ∧ (U i).v=0 ∧ (U i).e=0) →
    0≤final → 1≤M → τ≤final → M≤A*(1+Real.log (2+final))^σ →
    ‖jointWallSlice S cut (Fin.last N)‖≤Real.exp (r*τ+M^(d+4/3-α)/4+rough*M^(4/3:ℝ)*(ct*M^(d-κ))) →
    ‖wallForwardNodes S cut‖≤Real.exp (entrance*(1+M^p)) →
    JointWallRootGridPrice φ hφ a H R (Real.exp (B+Γ*final)) := by
  obtain ⟨B,Γ,hB,hΓ,est⟩ := joint_wall_uniform_root_price A σ d α κ ct r rough entrance p hA hd hα hκ hct hr hq he hp
  refine ⟨B,Γ,hB,hΓ,?_⟩
  intro φ hφ a H R final M τ N j T N₀ U cut S start last clock static htime hM ht bound core early
  refine ⟨N,j,T,N₀,U,start,last,clock,static,?_⟩
  have act : (jointWallSlice S cut (Fin.last N)).comp (wallForwardNodes S cut)=wallForwardNodes S (Fin.last N) := by
    apply ContinuousLinearMap.ext
    intro x
    exact joint_wall_slice_prefix S cut (Fin.last N) (Fin.le_last cut) x
  rw [←act]
  exact est final M τ _ _ htime hM ht bound core early
end KS.Stability