import KS.Stability.FiniteIntervals.HLCanonicalForward
import KS.Stability.JointWalls.ChildDomainInheritance
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The clamped pair produced at an active near destination satisfies the
native weighted forward-energy inequality on every affine time cell, from
the closed-domain qualifications of its actual mother. -/
theorem joint_wall_physical_pair_forward {κ d α : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤d) (budget : 4+κ<d*(κ/2000)) (ha : 0<α) :
    ∃ Γ₀ m : ℝ,0≤Γ₀ ∧ 1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {der : ℝ} {a n f : ℕ},
    ∀ (V₀ : ℝ) (p : (i : Fin (a+1)) → HLProtectedReceiver φ hφ (scaleAmplitude V₀ (κ/2000) i.val) d α)
    (t : Fin (n+1) → ℝ) (T : Fin n → ℝ≥0)
    (U : (c : Fin f) → (i : Fin n) → CanonicalWallCell φ hφ (t i.castSucc) (T i) der)
    (L D : Fin f → ℝ → ℝ) (mom : Fin f) (base vm ℓ k pref Γ : ℝ) (ix : ℤ)
    (Q : StoppedGridPair φ hφ L D mom (t 0) (t (Fin.last n)) base vm ℓ k ix),
    let A:=scaleAmplitude V₀ (κ/2000)
    let Anc:=jointWallPhysicalAncestor (fun i=>(p i).layer)
    let B:=fun i=>ancestorPhysical (Anc (t i)) (L Q.child (t i)) (D Q.child (t i))
    let S:=wallForwardNodes (fun i=>(U Q.child i).S)
    1≤V₀ → m≤A a → 1≤k → k^3=2*A a → 192≤pref → Γ₀≤Γ →
    |(p (Fin.last a)).layer.speed-Q.u|≤A a → Monotone t → 0<t 0 →
    (∀ i,t i.castSucc+(T i).val=t i.succ) →
    (∀ c i r,r∈Icc 0 (T i).val → L c (t i.castSucc+r)=(U c i).l+(U c i).v*r ∧ D c (t i.castSucc+r)=(U c i).d+(U c i).e*r) →
    (∀ c s,s∈Icc (t 0) (t (Fin.last n)) → 0<D c s) →
    (∀ i,|(U mom i).v| * (T i).val≤1 ∧ |(U mom i).v+(U mom i).e| * (T i).val≤1) →
    (∀ i,Icc (t 0) (t (Fin.last n))⊆Icc (p i).start (p i).finish) →
    (∀ i s,s∈Icc (t 0) (t (Fin.last n)) → ∀ x∈Icc (L mom s) (L mom s+D mom s), |x-(p i).center s|≤3*(p i).width) →
    ∀ x : CellL2,let y:=fun i=>S i (ancestorExp (B 0) x)
    let E:=fun i=>‖ancestorExp (-(B i)) (y i)‖^2
    ∀ i : Fin n,let leaf:=jointCanonicalLeaf (U Q.child i) (U mom i) (y i.castSucc) 0
      E i.succ+(∫ r,(leaf.weightedChild Anc r)^2 ∂timeMeasure (T i))/pref≤
        E i.castSucc*Real.exp (Γ*k^4*(t i.succ-t i.castSucc)) := by
  obtain ⟨Γ₀,m,gp,hm,go⟩:=finite_HL_canonical_forward hk hk₁ D1 budget ha
  refine ⟨Γ₀,m,gp,hm,?_⟩
  intro φ hφ der a n f V₀ p t T U L D mom base vm ℓ k pref Γ ix Q A Anc B S V1 active k1 cube pref0 price near ord pos clock charts wide small times space
  have within (i : Fin n) (r : ℝ) (rr : r∈Icc (0:ℝ) (T i).val) : t i.castSucc+r∈Icc (t 0) (t (Fin.last n)):=
    ⟨(ord (Fin.zero_le _)).trans (le_add_of_nonneg_right rr.1),
      (add_le_add (le_refl _) rr.2).trans ((clock i).trans_le (ord (Fin.le_last _)))⟩
  refine go V₀ a p t T (U Q.child) (U mom) (L Q.child) (D Q.child) Q.u k pref Γ
    V1 active k1 cube pref0 price near ord pos clock ?_ small times ?_
  · intro i r rr
    have hc:=charts Q.child i r rr
    have hm:=charts mom i r rr
    have atTime:=within i r rr
    refine ⟨hc.1,hc.2,?_,?_,?_,?_⟩
    · rw [←hc.2];exact wide _ _ atTime
    · rw [←hm.2];exact wide _ _ atTime
    · rw [←hm.1,←hc.1,(Q.clip _ atTime).1];exact le_max_left ..
    · rw [←hm.1,←hm.2,←hc.1,←hc.2,(Q.clip _ atTime).2];exact min_le_left ..
  · intro i j r rr x hx
    rw [←(charts mom i r rr).1,←(charts mom i r rr).2] at hx
    exact space j _ (within i r rr) x hx
end KS.Stability