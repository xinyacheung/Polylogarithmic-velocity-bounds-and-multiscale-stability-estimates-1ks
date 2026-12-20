import KS.Stability.JointWalls.DeepChildCriterion
import KS.Stability.FiniteIntervals.HLActualDeepSpectralRate
import KS.Stability.FiniteIntervals.HLGridRateCharge
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The actual weighted mass and full signed spatial energy on one
physical grid cell evaluated on its own adjoint evolution. -/
noncomputable def hLCellSpectralForms {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s M : ℝ} {T : ℝ≥0} {n : ℕ} (j : Fin (n+1)→PhysicalFiniteHeightLayer φ hφ)
    (U : CanonicalWallCell φ hφ s T M) (g : CellL2) (V α κ E₀ r : ℝ) : ℝ×ℝ :=
  let t:=s+T.val-r
  let l:=U.l+U.v*(T.val-r)
  let w:=U.d+U.e*(T.val-r)
  let Bb:=ancestorPhysical (jointWallPhysicalAncestor j (s+T.val)) (U.l+U.v*T.val) (U.d+U.e*T.val)
  let W:=U.V (ancestorExp (-Bb) g)
  let P:=W.agePath (projIcc 0 T.val T.property r)
  let q:=actualAncestorReverseWeight j s T.val U.l U.d U.v U.e
  let E:=roughCellPair (fun y=>q (r,y)) P P
  let Y:=fun x=>Real.exp (∑ i,(j i).observe 0 0 x t)*((Real.sqrt w)⁻¹*jetRep (W.ageCurvature r) ((x-l)/w))
  let comp:=(∫ x,deriv (physicalKSHeightSlope φ hφ t) x*(Y x)^2)/2
  let Δ:=fun x=>∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
  let G:=fun x=>∑ i,(j i).θ/2*((j i).observedGeometry 0 0 t x)
  let G₀:=fun x=>(j (Fin.last n)).θ/2*((j (Fin.last n)).observedGeometry 0 0 t x)
  (E,comp-(1/4:ℝ)*(∫ x,(deriv (deriv Y) x)^2)-(∫ x,Δ x*(Y x)^2)/8-
      ((∫ x,G x*(Y x)^2)-(∫ x,G₀ x*(Y x)^2))+
      (4-V^(4/3-α-2*κ)/256+E₀*V^(-2/3-α))*E)

/-- The rate premise of the true stopped mother recursion follows from
the accumulated full signed form on its own physical child mesh. Local
time rates may depend on the terminal test; their integral budget per
cell is uniform and added only once over the time mesh. -/
theorem finite_HL_receiver_spectral_criterion {κ D α c₁ σ : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤D) (budget : 4+κ<D*(κ/2000)) (ha : 0<α) (hsplit : 2*κ<α)
    (hE : 0<4/3-α-2*κ) (h₁ : α+2*κ<4*c₁/3) (h₃ : α+2*κ+8*c₁<27*σ) :
    ∃ E₀ m : ℝ,0≤E₀ ∧ 1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (V₀ : ℝ) (n : ℕ) (h rate : ℝ),let A:=scaleAmplitude V₀ (κ/2000)
    1≤V₀ → m≤A n →
    (∀ w : JointWallPhysicalReceiverWindow φ hφ A n D α,w.b-w.a=h →
      (∀ s∈Ioo w.a w.b,∀ x∈Ioo (w.L s) (w.L s+w.D s),let j:=(w.history (Fin.last n)).layer
        j.age*(A n)^(2-κ)/2≤j.bareObservation 0 0 s x) →
      ∀ G : JointWallPhysicalReceiverGrid w, ∃ charge : Fin G.n→ℝ,(∑ i,charge i)≤rate*(w.b-w.a) ∧
        ∀ i g,∃ ρ : ℝ→ℝ,IntervalIntegrable ρ volume 0 (G.T i).val ∧ (∀ᵐ r : ℝ,0≤ρ r) ∧
          (∫ r in 0..(G.T i).val,ρ r)≤charge i ∧
          ∀ᵐ r ∂volume.restrict (Ioo 0 (G.T i).val),
            let forms:=hLCellSpectralForms (fun k=>(w.history k).layer) (G.U i) g (A n) α κ E₀ r
            forms.2≤ρ r*forms.1) →
    JointWallDeepReceiverRate (φ:=φ) (hφ:=hφ) A n D α κ h rate := by
  obtain ⟨E₀,m,ep,hm,go⟩:=finite_HL_actual_deep_spectral_rate hk hk₁ D1 budget ha hsplit hE h₁ h₃
  refine ⟨E₀,m,ep,hm,?_⟩
  intro φ hφ V₀ n h rate A V1 active pay w dur deep G
  obtain ⟨charge,total,spectral⟩:=pay w dur deep G
  let j:=fun k=>(w.history k).layer
  let B:=fun i=>ancestorPhysical (jointWallPhysicalAncestor j (G.t i)) (w.L (G.t i)) (w.D (G.t i))
  have node (v : Fin (G.n+1)) : G.t v∈Icc w.a w.b:=by
    rw [←G.first,←G.last];exact ⟨G.ord (Fin.zero_le _),G.ord (Fin.le_last _)⟩
  have inside (i : Fin G.n) (r : ℝ) (hr : r∈Icc (0:ℝ) (G.T i).val) : G.t i.castSucc+r∈Icc w.a w.b := by
    have H:=(node i.succ).2
    rw [←G.clock i] at H
    constructor <;> linarith only [(node i.castSucc).1,H,hr.1,hr.2]
  have result:=finite_HL_grid_rate_charge (fun i=>(G.U i).S) B charge _ total (by
    intro i g
    obtain ⟨ρ,integrable,pos,sum,net⟩:=spectral i g
    let U:=G.U i
    have cell:=go V₀ n w.history (G.t i.castSucc) U g V1 active (w.start.trans_le (node _).1)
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
        simpa only [add_sub_assoc] using d) ρ integrable pos net
    have start:=G.charts i 0 ⟨le_rfl,(G.T i).property⟩
    simp only [add_zero,mul_zero] at start
    have en:=G.charts i (G.T i).val ⟨(G.T i).property,le_rfl⟩
    rw [G.clock i] at en
    have startB : B i.castSucc=ancestorPhysical (jointWallPhysicalAncestor j (G.t i.castSucc)) U.l U.d:=by dsimp only [B];rw [start.1,start.2]
    have endB : B i.succ=ancestorPhysical (jointWallPhysicalAncestor j (G.t i.castSucc+(G.T i).val))
        (U.l+U.v*(G.T i).val) (U.d+U.e*(G.T i).val):=by dsimp only [B];rw [G.clock i,en.1,en.2]
    dsimp only
    rw [startB,endB]
    exact cell.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr sum) (norm_nonneg _)))
  simpa only [B,G.first,G.last,JointWallPhysicalReceiverGrid.flow,j] using result
end KS.Stability