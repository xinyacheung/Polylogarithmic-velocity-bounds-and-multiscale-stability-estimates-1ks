import KS.Stability.FiniteIntervals.HLReceiverSpectralCriterion
import KS.Stability.JointWalls.SingleTerminalChain
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The state at each mesh face obtained by propagating the common
terminal datum through all later conjugated adjoint factors. -/
noncomputable def JointWallPhysicalReceiverGrid.suffix {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {A : ℕ→ℝ} {n : ℕ} {d α : ℝ} {w : JointWallPhysicalReceiverWindow φ hφ A n d α}
    (G : JointWallPhysicalReceiverGrid w) : Fin (G.n+1)→WallOp :=
  let j:=fun k=>(w.history k).layer
  let B:=fun i=>ancestorPhysical (jointWallPhysicalAncestor j (G.t i)) (w.L (G.t i)) (w.D (G.t i))
  wallReverseNodes (fun i=>jointWallConjugatedFlow (B i.castSucc) (B i.succ) (G.U i).S)
/-- Every charged grid cell belongs to the same actual adjoint trajectory.
The time integral is summed once along that trajectory over the entire window. -/
theorem joint_wall_single_terminal_receiver {κ D α c₁ σ : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤D) (budget : 4+κ<D*(κ/2000)) (ha : 0<α) (hsplit : 2*κ<α)
    (hE : 0<4/3-α-2*κ) (h₁ : α+2*κ<4*c₁/3) (h₃ : α+2*κ+8*c₁<27*σ) :
    ∃ E₀ m : ℝ,0≤E₀ ∧ 1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (V₀ : ℝ) (n : ℕ) (h rate : ℝ),let A:=scaleAmplitude V₀ (κ/2000)
    1≤V₀ → m≤A n →
    (∀ w : JointWallPhysicalReceiverWindow φ hφ A n D α,w.b-w.a=h →
      (∀ s∈Ioo w.a w.b,∀ x∈Ioo (w.L s) (w.L s+w.D s),let j:=(w.history (Fin.last n)).layer
        j.age*(A n)^(2-κ)/2≤j.bareObservation 0 0 s x) →
      ∀ (G : JointWallPhysicalReceiverGrid w) (g : CellL2),∃ ρ : Fin G.n→ℝ→ℝ,
        (∑ i,∫ r in 0..(G.T i).val,ρ i r)≤rate*(w.b-w.a) ∧
        ∀ i,IntervalIntegrable (ρ i) volume 0 (G.T i).val ∧ (∀ᵐ r : ℝ,0≤ρ i r) ∧
          ∀ᵐ r ∂volume.restrict (Ioo 0 (G.T i).val),
            let forms:=hLCellSpectralForms (fun k=>(w.history k).layer) (G.U i) (G.suffix i.succ g) (A n) α κ E₀ r
            forms.2≤ρ i r*forms.1) →
    JointWallDeepReceiverRate (φ:=φ) (hφ:=hφ) A n D α κ h rate := by
  obtain ⟨E₀,m,ep,hm,go⟩:=finite_HL_actual_deep_spectral_rate hk hk₁ D1 budget ha hsplit hE h₁ h₃
  refine ⟨E₀,m,ep,hm,?_⟩
  intro φ hφ V₀ n h rate A V1 active pay w dur deep G
  let j:=fun k=>(w.history k).layer
  let B:=fun i=>ancestorPhysical (jointWallPhysicalAncestor j (G.t i)) (w.L (G.t i)) (w.D (G.t i))
  have node (v : Fin (G.n+1)) : G.t v∈Icc w.a w.b:=by
    rw [←G.first,←G.last];exact ⟨G.ord (Fin.zero_le _),G.ord (Fin.le_last _)⟩
  have inside (i : Fin G.n) (r : ℝ) (hr : r∈Icc (0:ℝ) (G.T i).val) : G.t i.castSucc+r∈Icc w.a w.b := by
    have H:=(node i.succ).2
    rw [←G.clock i] at H
    constructor <;> linarith only [(node i.castSucc).1,H,hr.1,hr.2]
  suffices bound : ‖ContinuousLinearMap.adjoint G.flow‖≤Real.exp (rate*(w.b-w.a)) by
    simpa only [LinearIsometryEquiv.norm_map] using bound
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro g
  obtain ⟨ρ,total,spectral⟩:=pay w dur deep G g
  have result:=joint_wall_single_terminal_chain (fun i=>(G.U i).S) B g
    (fun i=>∫ r in 0..(G.T i).val,ρ i r) _ total (by
    intro i
    obtain ⟨integrable,pos,net⟩:=spectral i
    let v:=G.suffix i.succ g
    let U:=G.U i
    have cell:=go V₀ n w.history (G.t i.castSucc) U v V1 active (w.start.trans_le (node _).1)
      (fun r hr=>((G.charts i r hr).2 ▸ w.wide _ (inside i r hr))) (G.small i).1 (G.small i).2
      (fun k=>⟨(w.time k (node i.castSucc)).1,(G.clock i) ▸ (w.time k (node i.succ)).2⟩)
      (fun k r hr x hx=>w.space k _ (inside i r hr) x (by rwa [(G.charts i r hr).1,(G.charts i r hr).2]))
      (by
        intro r hr x hx
        have rev : (G.T i).val-r∈Icc (0:ℝ) (G.T i).val:=⟨sub_nonneg.mpr hr.2.le,sub_le_self _ hr.1.le⟩
        have within : G.t i.castSucc+((G.T i).val-r)∈Ioo w.a w.b:=by
          have H:=(node i.succ).2
          rw [←G.clock i] at H
          constructor <;> linarith only [(node i.castSucc).1,H,hr.1,hr.2]
        have d:=deep _ within x (by rwa [(G.charts i _ rev).1,(G.charts i _ rev).2])
        simpa only [add_sub_assoc] using d) (ρ i) integrable pos net
    have start:=G.charts i 0 ⟨le_rfl,(G.T i).property⟩
    simp only [add_zero,mul_zero] at start
    have en:=G.charts i (G.T i).val ⟨(G.T i).property,le_rfl⟩
    rw [G.clock i] at en
    have startB : B i.castSucc=ancestorPhysical (jointWallPhysicalAncestor j (G.t i.castSucc)) U.l U.d:=by dsimp only [B];rw [start.1,start.2]
    have endB : B i.succ=ancestorPhysical (jointWallPhysicalAncestor j (G.t i.castSucc+(G.T i).val))
        (U.l+U.v*(G.T i).val) (U.d+U.e*(G.T i).val):=by dsimp only [B];rw [G.clock i,en.1,en.2]
    change ‖ContinuousLinearMap.adjoint (jointWallConjugatedFlow (B i.castSucc) (B i.succ) U.S) v‖≤_
    rw [startB,endB]
    exact cell)
  simpa only [B,G.first,G.last,JointWallPhysicalReceiverGrid.flow,j] using result
end KS.Stability
