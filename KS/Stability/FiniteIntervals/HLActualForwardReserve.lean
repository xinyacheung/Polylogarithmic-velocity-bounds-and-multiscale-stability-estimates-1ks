import KS.Stability.FiniteIntervals.HLActualStoppedProtection
import KS.Stability.Clamped.ForwardJointGrid
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Uniform chronological forward reserve on a common fine affine mesh.
The signed energy and weighted square are those of the actual selected
child, on the same inherited ancestry as the reverse test. -/
theorem finite_HL_actual_forward_reserve {κ D α : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤D) (budget : 4+κ<D*(κ/2000)) (ha : 0<α) :
    ∃ Γ₀ m : ℝ,0≤Γ₀ ∧ 1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {Mc Mm : ℝ} {N : ℕ},
    ∀ (V₀ : ℝ) (n : ℕ),let A:=scaleAmplitude V₀ (κ/2000)
    ∀ (p : (i : Fin (n+1)) → HLProtectedReceiver φ hφ (A i.val) D α)
    (t : Fin (N+1) → ℝ) (leaf : Fin N → JointWallLeaf φ hφ Mc Mm) (f : Fin (N+1) → CellL2)
    (lc dc : ℝ → ℝ) (obs k pref Γ : ℝ),
    let Anc:=jointWallPhysicalAncestor (fun i=>(p i).layer)
    let E:=fun i=>‖ancestorExp (-(ancestorPhysical (Anc (t i)) (lc (t i)) (dc (t i)))) (f i)‖^2
    let X:=fun i=>∫ r,((leaf i).weightedChild Anc r)^2 ∂timeMeasure (leaf i).duration
    1≤V₀ → m≤A n → 1≤k → k^3=2*A n → 192≤pref → Γ₀≤Γ →
    |(p (Fin.last n)).layer.speed-obs|≤A n → Monotone t → 0<t 0 →
    (∀ i,(leaf i).start=t i.castSucc ∧ (leaf i).start+(leaf i).duration.val=t i.succ) →
    (∀ i,(leaf i).f=f i.castSucc ∧ (leaf i).W.path (terminalTime (leaf i).duration)=f i.succ) →
    (∀ i,let P:=leaf i;∀ r∈Icc 0 P.duration.val,
      lc (P.start+r)=P.lc+P.vc*r ∧ dc (P.start+r)=P.dc+P.ec*r ∧
      0<P.dc+P.ec*r ∧ 0<P.dm+P.em*r ∧ P.lm+P.vm*r≤P.lc+P.vc*r ∧
      P.lc+P.vc*r+(P.dc+P.ec*r)≤P.lm+P.vm*r+(P.dm+P.em*r)) →
    (∀ i, let P:=leaf i; |P.vm| * P.duration.val≤1 ∧ |P.vm+P.em| * P.duration.val≤1) →
    (∀ i t',t'∈Icc (t 0) (t (Fin.last N)) → t'∈Icc (p i).start (p i).finish) →
    (∀ i j, let P:=leaf i;∀ r∈Icc 0 P.duration.val,∀ x∈Icc (P.lm+P.vm*r) (P.lm+P.vm*r+(P.dm+P.em*r)),
       |x-(p j).center (P.start+r)|≤3*(p j).width) →
    (∀ i,MemLp ((leaf i).weightedChild Anc) 2 (timeMeasure (leaf i).duration)) ∧
    ∀ i,E i.succ+X i/pref≤E i.castSucc*Real.exp ((Γ*k^4)*(t i.succ-t i.castSucc)) := by
  obtain ⟨E0,ep,safe⟩:=finite_HL_actual_stopped_protection hk hk₁ D1 budget
  have g : 0<κ/2000 ∧ κ/2000<1 := ⟨by linarith,by linarith⟩
  obtain ⟨Γ₀,m,gp,hm,forward⟩:=actual_forward_joint_grid_steps ha g E0 ep
  refine ⟨Γ₀,m,gp,hm,?_⟩
  intro φ hφ Mc Mm N V₀ n A p t leaf f lc dc obs k pref Γ Anc E X V1 active k1 cube pref0 price near ord pos clock trace charts small times strip
  have amp (i : Fin (n+1)) : 1≤A i.val := Real.one_le_rpow V1 (pow_nonneg (by linarith only [g.2.le]) _)
  apply forward V₀ n (fun i=>(p i).layer) (fun i=>(p i).protection) t leaf f lc dc obs k pref Γ V1 active k1 cube pref0 price
  · intro i;rw [(p i).weight];congr 1; ring
  · exact fun i=>(p i).amplitude.le
  · intro i;rw [(p i).age];exact Real.one_le_rpow (amp i) (zero_le_one.trans D1)
  · exact ord
  · exact pos
  · exact clock
  · exact trace
  · exact charts
  · intro i
    let P:=leaf i
    have in0 (v : Fin (N+1)) : t v∈Icc (t 0) (t (Fin.last N)) := ⟨ord (Fin.zero_le _),ord (Fin.le_last _)⟩
    apply safe (fun j=>A j.val) p P.start P.duration.val P.lm P.dm P.vm P.em obs k amp
      (by rw [show P.start=t i.castSucc from (clock i).1];exact pos.trans_le (ord (Fin.zero_le _))) P.duration.property
      (fun r hr=>(charts i r hr).2.2.2.1) (small i).1 (small i).2
    · intro j
      rw [show P.start+P.duration.val=t i.succ from (clock i).2,show P.start=t i.castSucc from (clock i).1]
      exact ⟨(times j _ (in0 _)).1,(times j _ (in0 _)).2⟩
    · exact fun j=>strip i j
    · exact near
    · exact cube
end KS.Stability
