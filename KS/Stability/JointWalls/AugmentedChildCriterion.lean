import KS.Stability.JointWalls.RestrictedReceiverGrid
import KS.Stability.JointWalls.PhysicalFragmentPrice
import KS.Stability.JointWalls.NativeChildSlots
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Price all full child windows by the induction at the next amplitude.
Only the unique tail uses the physical rough estimate. Both refer to the
same actual grid and the same appended receiving layer. -/
theorem joint_wall_physical_child_criterion {κ d α : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤d) (budget : 4+κ<d*(κ/2000)) (ha : 0<α) :
    ∃ Γ₀ m : ℝ,0≤Γ₀ ∧ 1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {a z : ℕ},
    ∀ (V₀ : ℝ),let V:=scaleAmplitude V₀ (κ/2000)
    ∀ (j : Fin (a+1) → PhysicalFiniteHeightLayer φ hφ) (cur : HLProtectedReceiver φ hφ (V (a+1)) d α)
    (w : JointWallPhysicalReceiverWindow φ hφ V (a+1) d α) (G : JointWallPhysicalReceiverGrid w)
    (cut : Fin (z+1) → Fin (G.n+1)) (h rate pref Γ k stop : ℝ),
    (fun i=>(w.history i).layer)=Fin.snoc (α:=fun _=>PhysicalFiniteHeightLayer φ hφ) j cur.layer →
    cut 0=0 → Monotone cut → (∀ i : Fin z,G.t (cut i.succ)-G.t (cut i.castSucc)=h) →
    G.t (Fin.last G.n)-G.t (cut (Fin.last z))≤h →
    1≤V₀ → m≤V (a+1) → V (a+1)≤stop → 1≤k → k^3=2*V (a+1) → 192≤pref → Γ₀≤Γ →
    (∀ c : JointWallPhysicalReceiverWindow φ hφ V (a+1) d α,c.b-c.a=h →
      ∀ F : JointWallPhysicalReceiverGrid c,‖F.flow‖≤Real.exp (rate*(c.b-c.a))) →
    JointWallChildSlices (φ:=φ) (hφ:=hφ) (fun i=>(G.U i).S) G.t (jointWallPhysicalAncestor j)
      w.L w.D (V (a+1)) α d rate (Γ*(2*stop)^(4/3:ℝ)/2) h := by
  obtain ⟨Γ₀,m,gp,hm,go⟩:=joint_wall_physical_fragment_price hk hk₁ D1 budget ha
  refine ⟨Γ₀,m,gp,hm,?_⟩
  intro φ hφ a z V₀ V j cur w G cut h rate pref Γ k stop history first co duration rem V1 active low k1 cube pref0 price ih
  let B:=fun s=>ancestorPhysical (jointWallPhysicalAncestor (fun i=>(w.history i).layer) s) (w.L s) (w.D s)
  have split (s : ℝ) : B s=
      ancestorPhysical (jointWallPhysicalAncestor j s) (w.L s) (w.D s)+
      ancestorPhysical (jointWallPhysicalAncestor (fun _ : Fin 1=>cur.layer) s) (w.L s) (w.D s):=by
    dsimp only [B];rw [history];exact joint_wall_appended_ancestor j cur.layer s _ _
  have full (i : Fin z) := joint_wall_restricted_receiver_grid w G (cut i.castSucc) (cut i.succ)
    (co (Fin.castSucc_le_succ i))
  have tail:=go V₀ (a+1) w.history G.t G.T G.U w.L w.D k pref Γ stop (cut (Fin.last z)) (Fin.last G.n)
    V1 active low k1 cube pref0 price (Fin.le_last _) G.ord (G.first.symm ▸ w.start) G.clock G.charts
    (by rw [G.first,G.last];exact w.wide) G.small
    (by rw [G.first,G.last];exact w.time) (by
      intro i v r rr x hx
      rw [←(G.charts i r rr).1,←(G.charts i r rr).2] at hx
      have lo:=G.first.symm.trans_le ((G.ord (Fin.zero_le i.castSucc)).trans (le_add_of_nonneg_right rr.1))
      have hi:=(add_le_add (le_refl (G.t i.castSucc)) rr.2).trans ((G.clock i).trans_le ((G.ord (Fin.le_last _)).trans_eq G.last))
      exact w.space v _ ⟨lo,hi⟩ x hx)
  refine ⟨cur.layer,z,cut,first,co,?_,cur.age.le,cur.amplitude.le,rem,?_,?_⟩
  · rw [cur.weight];congr 1;ring
  · intro i
    obtain ⟨c,F,st,en,_,_,_,flow⟩:=full i
    have H:=ih c (by rw [st,en];exact duration i) F
    rw [flow,st,en] at H
    change ‖jointWallConjugatedFlow (B (G.t (cut i.castSucc))) (B (G.t (cut i.succ))) _‖≤_ at H
    exact ⟨duration i,by simpa only [split] using H⟩
  · change ‖jointWallConjugatedFlow (B _) (B _) _‖≤_ at tail
    simpa only [split] using tail
end KS.Stability