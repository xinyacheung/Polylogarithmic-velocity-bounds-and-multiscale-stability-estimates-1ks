import KS.Stability.JointWalls.StrictPairFromDeep
import KS.Stability.JointWalls.SingleTerminalSignedReceiver
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Only one terminal datum is chosen in each complete physical mesh.
Its adjoint suffixes determine every test entering the signed budget.
All time cells, including those with negative net form, are summed. -/
def JointWallTrajectoryBudget {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (A : ℕ → ℝ) (n : ℕ) (d α κ E₀ h rate : ℝ) : Prop :=
  ∀ w : JointWallPhysicalReceiverWindow φ hφ A n d α,w.b-w.a=h →
    (∀ s∈Ioo w.a w.b,∀ x∈Ioo (w.L s) (w.L s+w.D s),let j:=(w.history (Fin.last n)).layer
      j.age*(A n)^(2-κ)/2≤j.bareObservation 0 0 s x) →
    ∀ (G : JointWallPhysicalReceiverGrid w) (g : CellL2),∃ up : Fin G.n→ℝ→ℝ,
      (∑ i,2*∫ r in 0..(G.T i).val,up i r)≤((Real.exp (rate*(w.b-w.a)))^2-1)*‖g‖^2 ∧
      ∀ i,IntervalIntegrable (up i) volume 0 (G.T i).val ∧
        ∀ᵐ r ∂volume.restrict (Ioo 0 (G.T i).val),
          (hLCellSpectralForms (fun k=>(w.history k).layer) (G.U i) (G.suffix i.succ g) (A n) α κ E₀ r).2≤up i r

theorem joint_wall_strict_pair_from_trajectory (R : ℝ≥0) {κ d α c₁ σ : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤d) (budget : 4+κ<d*(κ/2000)) (hα : 0<α) (hs : 2*κ<α) (he : 0<4/3-α-2*κ)
    (h₁ : α+2*κ<4*c₁/3) (h₃ : α+2*κ+8*c₁<27*σ) :
    ∃ ct E₀ threshold : ℝ,0<ct ∧ 0≤E₀ ∧ 1<threshold ∧ ∀ floor deep : ℝ,threshold≤floor → 0≤deep →
    (∀ φ hφ,‖h1D1 φ‖≤(R:ℝ) → ∀ (V₀ : ℝ) (i : ℕ),let V:=scaleAmplitude V₀ (κ/2000)
      1≤V₀ → floor≤V i →
      JointWallTrajectoryBudget (φ:=φ) (hφ:=hφ) V i d α κ E₀ (ct*(V i)^(d-κ)) deep) →
    ∃ C β : ℝ,0<C ∧ 0≤β ∧ ∀ (T : ℝ≥0) (V W : RealH3),
      ‖h1D1 (h3ToH1 V.val)‖≤(R:ℝ) → ‖h1D1 (h3ToH1 W.val)‖≤(R:ℝ) →
      ∀ t : TimeInterval T,h2N2 (h3D1ToH2 (finiteH3HeightSolutionMap T V t)-h3D1ToH2 (finiteH3HeightSolutionMap T W t))≤
        C*Real.exp (β*t.val)*h2N2 (h3D1ToH2 (V.val-W.val)) := by
  obtain ⟨ct,tp,strict⟩:=joint_wall_strict_pair_from_deep R hk hk₁ D1 budget hα hs he
  obtain ⟨E,m,ep,hm,physical⟩:=joint_wall_single_terminal_signed_receiver hk hk₁ D1 budget hα hs he h₁ h₃
  refine ⟨ct,E,m,tp,ep,hm,?_⟩
  intro floor deep fl dp pay
  apply strict floor deep (hm.le.trans fl) dp
  intro φ hφ hR V₀ i V hV high
  exact physical V₀ i _ deep hV (fl.trans high) (pay φ hφ hR V₀ i hV high)
end KS.Stability
