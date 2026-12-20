import KS.Stability.Flanks.PhysicalGridRate
import KS.Stability.DeepWings.ActualSignedPhysicalClock
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

def FlankRatesPaid {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {A : ℕ→ℝ} {a : ℕ} {d α : ℝ} (w : JointWallPhysicalReceiverWindow φ hφ A a d α)
    (G : JointWallPhysicalReceiverGrid w) (η : ℝ) : Prop :=
  ∃ (R : ℝ) (rp : 0<R) (K : ℝ),0<K ∧ ∀ g : CellL2,∃ (bad : Set ℝ) (B : ℝ),
    MeasurableSet bad ∧ 0≤B ∧ B*((volume.restrict (Ioc w.a w.b)).real bad)≤η/2*(w.b-w.a) ∧
    ∀ i,∀ᵐ r ∂volume.restrict (Ioo 0 (G.T i).val),
      let F:=macroFlankGridForms w G g R rp K i r
      F.2≤(bad.indicator (fun _ : ℝ=>B) (G.t i.castSucc+(G.T i).val-r)-η)*F.1

theorem macro_flank_local_contraction {κ d α : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤d) (budget : 4+κ<d*(κ/2000)) {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {A : ℕ→ℝ} {a : ℕ} (w : JointWallPhysicalReceiverWindow φ hφ A a d α)
    (G : JointWallPhysicalReceiverGrid w) (amp : ∀ i : Fin (a+1),1≤A i.val)
    (η : ℝ) (large : 2*Real.log 18≤η/8*(w.b-w.a)) (paid : FlankRatesPaid w G η) :
    ‖G.flow‖≤Real.exp (-(η/8*(w.b-w.a))) := by
  let gain:=η/8*(w.b-w.a)
  have lg : Real.log 2≤2*gain:=by
    have H:=Real.log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≤18)
    dsimp only [gain]
    linarith only [H,large,Real.log_nonneg (by norm_num : (1:ℝ)≤2)]
  suffices bound : ‖ContinuousLinearMap.adjoint G.flow‖≤Real.exp (-gain) by
    simpa only [LinearIsometryEquiv.norm_map,gain] using bound
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro g
  obtain ⟨R,rp,K,kp,allg⟩:=paid
  obtain ⟨bad,B,bm,_,fee,rates⟩:=allg g
  let ρ:=fun (i : Fin G.n) (r : ℝ)=>bad.indicator (fun _ : ℝ=>B) (G.t i.castSucc+(G.T i).val-r)-η
  obtain ⟨integr,clock⟩:=actual_deep_wing_one_signed_clock_across_grid G.t G.ord (fun i=>(G.T i).val) G.clock bad bm B η
  rw [G.first,G.last] at clock
  have cap : (∑ i,∫ r in 0..(G.T i).val,ρ i r)≤ -4*gain:=by
    rw [show (∑ i,∫ r in 0..(G.T i).val,ρ i r)=_ from clock]
    dsimp only [gain]
    linarith only [fee]
  have est:=macro_flank_physical_grid_rate hk hk₁ D1 budget w G amp R rp K kp g ρ _ cap
    (fun i=>⟨integr i,rates i⟩)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mp
  rw [mul_pow]
  apply est.trans (mul_le_mul_of_nonneg_right _ (sq_nonneg _))
  calc
    2*Real.exp (-4*gain)=Real.exp (Real.log 2+ -4*gain):=by rw [Real.exp_add,Real.exp_log (by norm_num)]
    _≤Real.exp (-gain+ -gain):=Real.exp_le_exp.mpr (by linarith only [lg])
    _=_:=by rw [Real.exp_add,pow_two]

end KS.Stability
