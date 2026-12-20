import KS.Stability.FiniteIntervals.HLCanonicalForward
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Uniform terminal price for the exact clamped propagator, with the
terminal-window certificate constructed from its actual geometric ancestry. -/
theorem finite_HL_actual_terminal_price {κ d α : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤d) (budget : 4+κ<d*(κ/2000)) (ha : 0<α) :
    ∃ Γ₀ m : ℝ,0≤Γ₀ ∧ 1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {M : ℝ} {N : ℕ},
    ∀ (V₀ : ℝ) (n : ℕ),let A:=scaleAmplitude V₀ (κ/2000)
    ∀ (p : (i : Fin (n+1)) → HLProtectedReceiver φ hφ (A i.val) d α)
    (t : Fin (N+1) → ℝ) (T : Fin N → ℝ≥0)
    (U : (i : Fin N) → CanonicalWallCell φ hφ (t i.castSucc) (T i) M)
    (L D : ℝ → ℝ) (k pref Γ stop : ℝ),
    let Anc:=jointWallPhysicalAncestor (fun i=>(p i).layer)
    let B:=fun i=>ancestorPhysical (Anc (t i)) (L (t i)) (D (t i))
    let S:=wallForwardNodes (fun i=>(U i).S)
    let e:=Fin.last N
    let H:=t e-t 0
    let X:=jointWallConjugatedFlow (B 0) (B e) (S e)
    1≤V₀ → m≤A n → A n≤stop → 1≤k → k^3=2*A n → 192≤pref → Γ₀≤Γ →
    Monotone t → 0<t 0 → (∀ i,t i.castSucc+(T i).val=t i.succ) →
    (∀ i r,r∈Icc 0 (T i).val → L (t i.castSucc+r)=(U i).l+(U i).v*r ∧ D (t i.castSucc+r)=(U i).d+(U i).e*r) →
    (∀ s∈Icc (t 0) (t e),0<D s) →
    (∀ i, |(U i).v| * (T i).val≤1 ∧ |(U i).v+(U i).e| * (T i).val≤1) →
    (∀ i t',t'∈Icc (t 0) (t e) → t'∈Icc (p i).start (p i).finish) →
    (∀ i j r,r∈Icc 0 (T i).val → ∀ x∈Icc ((U i).l+(U i).v*r) ((U i).l+(U i).v*r+((U i).d+(U i).e*r)),
       |x-(p j).center (t i.castSucc+r)|≤3*(p j).width) →
    JointWallTerminalWindow (φ:=φ) (hφ:=hφ) X H stop Γ pref ∧ ‖X‖≤Real.exp (Γ*(2*stop)^(4/3:ℝ)/2*H) := by
  obtain ⟨Γ₀,m,gp,hm,go⟩:=finite_HL_canonical_forward hk hk₁ D1 budget ha
  refine ⟨Γ₀,m,gp,hm,?_⟩
  intro φ hφ M N V₀ n A p t T U L D k pref Γ stop Anc B S e H X V1 active low k1 cube pref0 price ord pos clock charts wide small times strip
  have E : JointWallTerminalWindow (φ:=φ) (hφ:=hφ) X H stop Γ pref := by
    refine ⟨N,n+1,(fun i=>(p i).layer),t,T,M,U,L,D,k,rfl,rfl,ord,zero_le_one.trans k1,by linarith only [cube,low],
      clock,charts,wide,?_⟩
    apply go V₀ n p t T U U L D (p (Fin.last n)).layer.speed k pref Γ V1 active k1 cube pref0 price
      (by rw [sub_self,abs_zero];exact (zero_lt_one.trans hm).le.trans active) ord pos clock _ small times strip
    intro i r hr
    have inside : t i.castSucc+r∈Icc (t 0) (t e) := by
      exact ⟨(ord (Fin.zero_le _)).trans (le_add_of_nonneg_right hr.1),
        by linarith only [hr.2,clock i,ord (Fin.le_last i.succ)]⟩
    have dpos:=wide _ inside
    rw [(charts i r hr).2] at dpos
    exact ⟨(charts i r hr).1,(charts i r hr).2,dpos,dpos,le_rfl,le_rfl⟩
  exact ⟨E,joint_wall_terminal_window_price X H stop Γ pref (gp.trans price) (by linarith only [pref0]) E⟩
end KS.Stability
