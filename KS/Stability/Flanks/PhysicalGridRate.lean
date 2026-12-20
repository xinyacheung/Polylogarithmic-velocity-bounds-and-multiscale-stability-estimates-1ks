import KS.Stability.Flanks.CellSignedRate
import KS.Stability.Flanks.CanonicalEndpoints
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The measured physical energy and its exact PDE derivative on the
suffix coming from the one terminal datum of the whole clamped grid. -/
noncomputable def macroFlankGridForms {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {A : ℕ→ℝ} {a : ℕ} {d α : ℝ} (w : JointWallPhysicalReceiverWindow φ hφ A a d α)
    (G : JointWallPhysicalReceiverGrid w) (g : CellL2) (R : ℝ) (rp : 0<R) (K : ℝ)
    (i : Fin G.n) (r : ℝ) : ℝ×ℝ :=
  let U:=G.U i
  let s:=G.t i.castSucc
  let t:=(G.T i).val
  let j:=fun k=>(w.history k).layer
  let Bb:=ancestorPhysical (jointWallPhysicalAncestor j (s+t)) (U.l+U.v*t) (U.d+U.e*t)
  let W:=U.V (ancestorExp (-Bb) (G.suffix i.succ g))
  macroFlankCellForms j U.l U.d U.v U.e W R rp K r

theorem macro_flank_physical_grid_rate {κ d α : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤d) (budget : 4+κ<d*(κ/2000)) {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {A : ℕ→ℝ} {a : ℕ} (w : JointWallPhysicalReceiverWindow φ hφ A a d α)
    (G : JointWallPhysicalReceiverGrid w) (amp : ∀ i : Fin (a+1),1≤A i.val)
    (R : ℝ) (rp : 0<R) (K : ℝ) (kp : 0<K) (g : CellL2)
    (ρ : Fin G.n→ℝ→ℝ) (tot : ℝ) (charge : (∑ i,∫ r in 0..(G.T i).val,ρ i r)≤tot)
    (over : ∀ i,IntervalIntegrable (ρ i) volume 0 (G.T i).val ∧
      ∀ᵐ r ∂volume.restrict (Ioo 0 (G.T i).val),
        let F:=macroFlankGridForms w G g R rp K i r
        F.2≤ρ i r*F.1) :
    ‖ContinuousLinearMap.adjoint G.flow g‖^2≤2*Real.exp tot*‖g‖^2 := by
  let j:=fun k=>(w.history k).layer
  let B:=fun i=>ancestorPhysical (jointWallPhysicalAncestor j (G.t i)) (w.L (G.t i)) (w.D (G.t i))
  have node (v : Fin (G.n+1)) : G.t v∈Icc w.a w.b:=by
    rw [←G.first,←G.last];exact ⟨G.ord (Fin.zero_le _),G.ord (Fin.le_last _)⟩
  have inside (i : Fin G.n) (r : ℝ) (hr : r∈Icc (0:ℝ) (G.T i).val) : G.t i.castSucc+r∈Icc w.a w.b := by
    have H:=(node i.succ).2
    rw [←G.clock i] at H
    constructor <;> linarith only [(node i.castSucc).1,H,hr.1,hr.2]
  apply macro_flank_weighted_suffix w G R rp K kp g _ tot charge
  intro i
  let s:=G.t i.castSucc
  let T:=(G.T i).val
  let U:=G.U i
  let h:=G.suffix i.succ g
  let Ba:=ancestorPhysical (jointWallPhysicalAncestor j s) U.l U.d
  let Bb:=ancestorPhysical (jointWallPhysicalAncestor j (s+T)) (U.l+U.v*T) (U.d+U.e*T)
  let W:=U.V (ancestorExp (-Bb) h)
  let F:=macroFlankCellForms j U.l U.d U.v U.e W R rp K
  let I:=∫ r in 0..T,ρ i r
  have cell:=macro_flank_cell_signed_rate hk hk₁ D1 budget w.history U.l U.d U.v U.e W R rp K kp amp
    (w.start.trans_le (node _).1) (fun r hr=>((G.charts i r hr).2 ▸ w.wide _ (inside i r hr)))
    (G.small i).1 (G.small i).2
    (fun k=>⟨(w.time k (node i.castSucc)).1,(G.clock i) ▸ (w.time k (node i.succ)).2⟩)
    (fun k r hr x hx=>w.space k _ (inside i r hr) x (by rwa [(G.charts i r hr).1,(G.charts i r hr).2]))
    (ρ i) (fun _=>0) (over i).1 (by simp) (by simpa only [macroFlankGridForms,add_zero,U,W,j,h,Bb,T,s] using (over i).2)
  have pay : Real.exp (-I)*(F T).1≤(F 0).1 := by
    simpa only [mul_zero,intervalIntegral.integral_zero,add_zero] using cell
  have billed:=mul_le_mul_of_nonneg_left pay (Real.exp_pos I).le
  rw [←mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at billed
  obtain ⟨terminal,initial⟩:=macro_flank_canonical_endpoints j U h R rp K
  change (F 0).1=_ at terminal
  change (F T).1=_ at initial
  rw [initial,terminal] at billed
  have st:=G.charts i 0 ⟨le_rfl,(G.T i).property⟩
  simp only [add_zero,mul_zero] at st
  have en:=G.charts i (G.T i).val ⟨(G.T i).property,le_rfl⟩
  rw [G.clock i] at en
  have sa : B i.castSucc=Ba:=by dsimp only [B,Ba,s,U];rw [st.1,st.2]
  have sb : B i.succ=Bb:=by dsimp only [B,Bb,s,T,U];rw [G.clock i,en.1,en.2]
  have link : G.suffix i.castSucc g=ContinuousLinearMap.adjoint (jointWallConjugatedFlow Ba Bb U.S) h := by
    rw [←sa,←sb]
    simp only [JointWallPhysicalReceiverGrid.suffix,wallReverseNodes,Fin.reverseInduction_castSucc,ContinuousLinearMap.comp_apply,h,B,j,U]
  change macroFlankMass _ _ R rp K _ _ _ (G.suffix i.castSucc g)≤Real.exp I*macroFlankMass _ _ R rp K _ _ _ h
  rw [link,st.1,st.2,en.1,en.2,←G.clock i]
  exact billed

end KS.Stability

