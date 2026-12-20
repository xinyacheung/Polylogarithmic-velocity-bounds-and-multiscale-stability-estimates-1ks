import KS.Stability.JointWalls.StrictPairFromTrajectory
import KS.Stability.JointWalls.LocalizedGridNet
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Signed excess over the curvature threshold on the canonical test of
a particular cell. The entire fourth-order bending stays favorable. -/
noncomputable def jointWallCurvatureExcess {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {A : ℕ→ℝ} {n : ℕ} {d α : ℝ} {w : JointWallPhysicalReceiverWindow φ hφ A n d α}
    (G : JointWallPhysicalReceiverGrid w) (i : Fin G.n) (g : CellL2) (κ E₀ r : ℝ) : ℝ :=
  let V:=A n
  let η:=V^(4/3-α-2*κ)/512
  let j:=fun k=>(w.history k).layer
  let U:=G.U i
  let T:=(G.T i).val
  let s:=G.t i.castSucc
  let Bb:=ancestorPhysical (jointWallPhysicalAncestor j (s+T)) (U.l+U.v*T) (U.d+U.e*T)
  let W:=U.V (ancestorExp (-Bb) g)
  let t:=s+T-r
  let l:=U.l+U.v*(T-r)
  let b:=U.d+U.e*(T-r)
  let Y:=fun x=>Real.exp (∑ k,(j k).observe 0 0 x t)*((Real.sqrt b)⁻¹*jetRep (W.ageCurvature r) ((x-l)/b))
  let D:=fun x=>∫ u in x..x+4*V/η,(deriv (deriv (physicalKSHeightSlope φ hφ t)) u)^2
  let F:=hLCellSpectralForms j U g V α κ E₀ r
  (8*V/η^2)*((∫ x in l..l+b,D x*(Y x)^2)-(η^3/(16*V))*F.1)-(∫ x,(deriv (deriv Y) x)^2)/4

/-- Only one terminal datum is chosen in each complete physical mesh.
Its adjoint suffixes determine every test entering the signed budget.
All time cells, including those with negative net form, are summed. -/
def JointWallCurvatureTrajectoryBudget {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (A : ℕ → ℝ) (n : ℕ) (d α κ E₀ h rate : ℝ) : Prop :=
  ∀ w : JointWallPhysicalReceiverWindow φ hφ A n d α,w.b-w.a=h →
    (∀ s∈Ioo w.a w.b,∀ x∈Ioo (w.L s) (w.L s+w.D s),let j:=(w.history (Fin.last n)).layer
      j.age*(A n)^(2-κ)/2≤j.bareObservation 0 0 s x) →
    ∀ (G : JointWallPhysicalReceiverGrid w) (g : CellL2),∃ up : Fin G.n→ℝ→ℝ,
      (∑ i,2*∫ r in 0..(G.T i).val,up i r)≤((Real.exp (rate*(w.b-w.a)))^2-1)*‖g‖^2 ∧
      ∀ i,IntervalIntegrable (up i) volume 0 (G.T i).val ∧
        ∀ᵐ r ∂volume.restrict (Ioo 0 (G.T i).val),
          jointWallCurvatureExcess G i (G.suffix i.succ g) κ E₀ r≤up i r

theorem joint_wall_strict_pair_from_curvature_trajectory (R : ℝ≥0) {κ d α c₁ σ : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤d) (budget : 4+κ<d*(κ/2000)) (hα : 0<α) (hs : 2*κ<α) (he : 0<4/3-α-2*κ)
    (h₁ : α+2*κ<4*c₁/3) (h₃ : α+2*κ+8*c₁<27*σ) :
    ∃ ct E₀ threshold : ℝ,0<ct ∧ 0≤E₀ ∧ 1<threshold ∧ ∀ floor deep : ℝ,threshold≤floor → 0≤deep →
    (∀ φ hφ,‖h1D1 φ‖≤(R:ℝ) → ∀ (V₀ : ℝ) (i : ℕ),let V:=scaleAmplitude V₀ (κ/2000)
      1≤V₀ → floor≤V i →
      JointWallCurvatureTrajectoryBudget (φ:=φ) (hφ:=hφ) V i d α κ E₀ (ct*(V i)^(d-κ)) deep) →
    ∃ C β : ℝ,0<C ∧ 0≤β ∧ ∀ (T : ℝ≥0) (V W : RealH3),
      ‖h1D1 (h3ToH1 V.val)‖≤(R:ℝ) → ‖h1D1 (h3ToH1 W.val)‖≤(R:ℝ) →
      ∀ t : TimeInterval T,h2N2 (h3D1ToH2 (finiteH3HeightSolutionMap T V t)-h3D1ToH2 (finiteH3HeightSolutionMap T W t))≤
        C*Real.exp (β*t.val)*h2N2 (h3D1ToH2 (V.val-W.val)) := by
  obtain ⟨ct,E,m,tp,ep,hm,strict⟩:=joint_wall_strict_pair_from_trajectory R hk hk₁ D1 budget hα hs he h₁ h₃
  obtain ⟨k,_,margin⟩:=joint_wall_curvature_cutoff hα (zero_le_one.trans D1) he ep
  refine ⟨ct,E,max m k,tp,ep,hm.trans_le (le_max_left ..),?_⟩
  intro floor deep fl dp pay
  apply strict floor deep ((le_max_left ..).trans fl) dp
  intro φ hφ rad V₀ i V hV high w dur depth G g
  have amp (k : Fin (i+1)) : 1≤V k.val:=Real.one_le_rpow hV (pow_nonneg (by linarith only [hk₁]) _)
  obtain ⟨pos,collar,reserve⟩:=margin (V i) ((le_max_right ..).trans (fl.trans high))
  obtain ⟨up,total,over⟩:=pay φ hφ rad V₀ i hV high w dur depth G g
  refine ⟨up,total,?_⟩
  intro j
  obtain ⟨int,net⟩:=over j
  refine ⟨int,?_⟩
  have H:=joint_wall_localized_grid_net w G j (G.suffix j.succ g) amp pos collar reserve
  filter_upwards [H,net] with r light heavy
  exact light.trans heavy
end KS.Stability

