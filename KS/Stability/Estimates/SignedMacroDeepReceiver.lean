import KS.Stability.Estimates.SignedMacroRefineClock
import KS.Stability.Estimates.SignedMacroSliceProduct
import KS.Stability.JointWalls.RestrictedReceiverGrid
import KS.Stability.JointWalls.PhysicalFragmentPrice
import KS.Stability.JointWalls.DeepChildCriterion
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Uniform nonexpansion on every genuine complete short deep window
implies the long-window rate. The cost of the one unmatched fragment is
estimated by the physical forward energy on its exact canonical slice. -/
theorem signed_macro_deep_receiver {κ d α : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤d) (budget : 4+κ<d*(κ/2000)) (ha : 0<α) :
    ∃ Γ₀ m : ℝ,0≤Γ₀ ∧ 1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (V₀ : ℝ) (n : ℕ),let A:=scaleAmplitude V₀ (κ/2000)
    ∀ (T H k Γ rate : ℝ),0<T → 1≤V₀ → m≤A n → 1≤k → k^3=2*A n → Γ₀≤Γ →
    Γ*(2*A n)^(4/3:ℝ)/2*T≤rate*H →
    JointWallDeepReceiverRate (φ:=φ) (hφ:=hφ) A n d α κ T 0 →
    JointWallDeepReceiverRate (φ:=φ) (hφ:=hφ) A n d α κ H rate := by
  obtain ⟨γ,m,γp,m1,go⟩:=joint_wall_physical_fragment_price hk hk₁ D1 budget ha
  refine ⟨γ,m,γp,m1,?_⟩
  intro φ hφ V₀ n A T H k Γ rate Tp V1 active k1 cube price fee short w dur deep G
  obtain ⟨F,z,cut,agree,first,ord,lens,rem⟩:=signed_macro_refine_clock w G Tp
  let B:=fun i=>ancestorPhysical (jointWallPhysicalAncestor (fun j=>(w.history j).layer) (F.t i))
    (w.L (F.t i)) (w.D (F.t i))
  have p0 : 0≤Γ*(2*A n)^(4/3:ℝ)/2 := by
    have vp:=zero_lt_one.trans (m1.trans_le active)
    have gg:=γp.trans price
    positivity
  have tail:=go V₀ n w.history F.t F.T F.U w.L w.D k 192 Γ (A n) (cut (Fin.last z)) (Fin.last F.n)
    V1 active le_rfl k1 cube le_rfl price (Fin.le_last _) F.ord (F.first.symm ▸ w.start) F.clock F.charts
    (by rw [F.first,F.last];exact w.wide) F.small (by rw [F.first,F.last];exact w.time) (by
      intro i v r rr x hx
      rw [←(F.charts i r rr).1,←(F.charts i r rr).2] at hx
      have lo:=F.first.symm.trans_le ((F.ord (Fin.zero_le i.castSucc)).trans (le_add_of_nonneg_right rr.1))
      have hi:=(add_le_add (le_refl (F.t i.castSucc)) rr.2).trans ((F.clock i).trans_le ((F.ord (Fin.le_last _)).trans_eq F.last))
      exact w.space v _ ⟨lo,hi⟩ x hx)
  have pay:=signed_macro_slice_product (fun i=>(F.U i).S) B cut first ord (rate*H)
  have blocks (i : Fin z) := joint_wall_restricted_receiver_grid w F (cut i.castSucc) (cut i.succ)
    (ord (Fin.castSucc_le_succ i))
  have bound:=pay (by
    intro i
    obtain ⟨c,J,st,en,L,D,history,flow⟩:=blocks i
    have lo:=F.first.symm.trans_le (F.ord (Fin.zero_le (cut i.castSucc)))
    have hi:=(F.ord (Fin.le_last (cut i.succ))).trans_eq F.last
    have estimate:=short c (by rw [st,en];exact lens i) (by
      intro s hs x hx
      rw [st,en] at hs
      rw [L,D] at hx
      rw [history]
      exact deep s ⟨lo.trans_lt hs.1,hs.2.trans_le hi⟩ x hx) J
    simpa only [flow,zero_mul,Real.exp_zero,B] using estimate) (by
    apply tail.trans (Real.exp_le_exp.mpr ?_)
    rw [F.last]
    exact (mul_le_mul_of_nonneg_left rem.le p0).trans fee)
  rw [agree,dur]
  simpa only [B,F.first,F.last,JointWallPhysicalReceiverGrid.flow] using bound
end KS.Stability
