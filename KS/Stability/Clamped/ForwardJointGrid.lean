import KS.Stability.Clamped.ForwardJointLeafProtected
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

set_option maxHeartbeats 1500000 in
/-- The forward premise of the weighted stopped partition follows on
the actual chronological grid. A single exponent is chosen before
requesting all of the real mother protection certificates. -/
theorem actual_forward_joint_grid_steps {a g : ℝ} (ha : 0<a) (hg : 0<g ∧ g<1)
    (E₀ : ℝ) (hE₀ : 0≤E₀) :
    ∃ Γ₀ m : ℝ,0≤Γ₀ ∧ 1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {Mc Mm : ℝ} {N : ℕ}
    (V₀ : ℝ) (n : ℕ) (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ)
    (cert : ∀ i,ObservedAncestorProtection (j i))
    (t : Fin (N+1) → ℝ) (leaf : Fin N → JointWallLeaf φ hφ Mc Mm) (f : Fin (N+1) → CellL2)
    (lc dc : ℝ → ℝ) (obs k pref Γ : ℝ),
    let V := scaleAmplitude V₀ g n
    let B := jointWallPhysicalAncestor j
    let F := fun i => ‖ancestorExp (-(ancestorPhysical (B (t i)) (lc (t i)) (dc (t i)))) (f i)‖^2
    let X := fun i => ∫ r,((leaf i).weightedChild B r)^2 ∂timeMeasure (leaf i).duration
    1≤V₀ → m≤V → 1≤k → k^3=2*V → 192≤pref → Γ₀≤Γ →
    (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+a))) →
    (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) →
    (∀ i,1≤(j i).age) →
    Monotone t → 0<t 0 →
    (∀ i,(leaf i).start=t i.castSucc ∧ (leaf i).start+(leaf i).duration.val=t i.succ) →
    (∀ i,(leaf i).f=f i.castSucc ∧ (leaf i).W.path (terminalTime (leaf i).duration)=f i.succ) →
    (∀ i,let P := leaf i; ∀ r∈Icc 0 P.duration.val,
      lc (P.start+r)=P.lc+P.vc*r ∧ dc (P.start+r)=P.dc+P.ec*r ∧
      0<P.dc+P.ec*r ∧ 0<P.dm+P.em*r ∧ P.lm+P.vm*r≤P.lc+P.vc*r ∧
      P.lc+P.vc*r+(P.dc+P.ec*r)≤P.lm+P.vm*r+(P.dm+P.em*r)) →
    (∀ i,let P := leaf i
      let T := P.duration
      let time := fun r : ℝ => P.start+T.val-r
      let x₀ := fun r : ℝ => P.lm+P.vm*(T.val-r)
      let w := fun r : ℝ => P.dm+P.em*(T.val-r)
    (∀ a h,0<a → a<h → h<T.val → ∃ a₀ b₀ c₀ d₀ A B δ : ℝ,
      0<a₀ ∧ a₀≤b₀ ∧ (∀ i t,t∈Icc a₀ b₀ → t∈Icc (j i).a (j i).b) ∧
      (∀ i t,t∈Icc a₀ b₀ → ∀ x∈Icc c₀ d₀,
        x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈Ioo ((j i).u+4*(j i).age*((j i).L:ℝ))
          ((j i).v-4*(j i).age*((j i).L:ℝ))) ∧ A<a ∧ h<B ∧ 0<δ ∧
      MapsTo (ancestorReverseChart P.start T.val P.lm P.dm P.vm P.em)
        (Icc A B ×ˢ Icc (-δ) (1+δ)) (Ioo a₀ b₀ ×ˢ Ioo c₀ d₀)) ∧
    (∀ r∈Ioo (0:ℝ) T.val,∀ y∈Ioo (0:ℝ) 1,∀ i,
      ancestorReverseChart P.start T.val P.lm P.dm P.vm P.em (r,y)∈(cert i).domain 0 0) ∧
    (∀ r∈Ioo (0:ℝ) T.val,∀ x∈Ioo (x₀ r) (x₀ r+w r),
      (∃ p₀,ProtectedActualFootPast φ hφ p₀ (time r) x V) ∧
      |physicalKSHeightSlope φ hφ (time r) x-obs|≤k^3 ∧ ∀ i,
        let z := x-(j i).speed*(time r-(j i).epoch)
        |physicalKSHeightLinearTerm φ hφ (time r) ((j i).finiteLeft (time r) z+(j i).speed*(time r-(j i).epoch))|≤E₀ ∧
        |physicalKSHeightLinearTerm φ hφ (time r) ((j i).finiteRight (time r) z+(j i).speed*(time r-(j i).epoch))|≤E₀)) →
    (∀ i,MemLp ((leaf i).weightedChild B) 2 (timeMeasure (leaf i).duration)) ∧
    ∀ i,F i.succ+X i/pref≤F i.castSucc*Real.exp ((Γ*k^4)*(t i.succ-t i.castSucc)) := by
  obtain ⟨Γ₀,m,hΓ₀,hm,Leaf⟩ := actual_forward_joint_leaf_stopped_shell ha hg E₀ hE₀
  refine ⟨Γ₀,m,hΓ₀,hm,?_⟩
  intro φ hφ Mc Mm N V₀ n j cert t leaf f lc dc obs k pref Γ V B F X h0 hV hk amp hp hΓ θ cap ages ord pos clock traces geom protect
  have H (i : Fin N) :=
    Leaf V₀ n (leaf i) j cert obs k pref
      (by rw [(clock i).1];exact pos.trans_le (ord (Fin.zero_le _)))
      (fun r hr => ⟨(geom i r hr).2.2.1,(geom i r hr).2.2.2.1⟩)
      (fun r hr => (geom i r hr).2.2.2.2)
      h0 hV hk amp hp θ cap ages (protect i)
  refine ⟨fun i => (H i).1,?_⟩
  intro i
  let L := leaf i
  let T := L.duration
  obtain ⟨lc0,dc0,_,_,_,_⟩ := geom i 0 ⟨le_rfl,T.property⟩
  obtain ⟨lc1,dc1,_,_,_,_⟩ := geom i T.val ⟨T.property,le_rfl⟩
  change lc (L.start+0)=L.lc+L.vc*0 at lc0
  change dc (L.start+0)=L.dc+L.ec*0 at dc0
  change lc (L.start+T.val)=L.lc+L.vc*T.val at lc1
  change dc (L.start+T.val)=L.dc+L.ec*T.val at dc1
  have dur : T.val=t i.succ-t i.castSucc := by
    have h := (clock i).2
    change L.start+T.val=t i.succ at h
    have e : L.start=t i.castSucc := (clock i).1
    linarith only [e,h]
  have F0 : 0≤F i.castSucc := sq_nonneg _
  have expect := (H i).2
  change ‖ancestorExp (-(ancestorPhysical (B (L.start+T.val)) (L.lc+L.vc*T.val)
    (L.dc+L.ec*T.val))) (L.W.path (terminalTime T))‖^2+X i/pref≤
    ‖ancestorExp (-(ancestorPhysical (B (L.start+0)) (L.lc+L.vc*0)
      (L.dc+L.ec*0))) L.f‖^2*Real.exp (Γ₀*k^4*T.val) at expect
  have t0 : L.start+0=t i.castSucc := (add_zero _).trans (clock i).1
  have t1 : L.start+T.val=t i.succ := (clock i).2
  have l0 : L.lc+L.vc*0=lc (t i.castSucc) := lc0.symm.trans (congrArg lc t0)
  have d0 : L.dc+L.ec*0=dc (t i.castSucc) := dc0.symm.trans (congrArg dc t0)
  have l1 : L.lc+L.vc*T.val=lc (t i.succ) := lc1.symm.trans (congrArg lc t1)
  have d1 : L.dc+L.ec*T.val=dc (t i.succ) := dc1.symm.trans (congrArg dc t1)
  have Q0 : -(ancestorPhysical (B (L.start+0)) (L.lc+L.vc*0) (L.dc+L.ec*0))=
      -(ancestorPhysical (B (t i.castSucc)) (lc (t i.castSucc)) (dc (t i.castSucc))) := by
    rw [t0,l0,d0]
  have Q1 : -(ancestorPhysical (B (L.start+T.val)) (L.lc+L.vc*T.val) (L.dc+L.ec*T.val))=
      -(ancestorPhysical (B (t i.succ)) (lc (t i.succ)) (dc (t i.succ))) := by
    rw [t1,l1,d1]
  have E0 : ‖ancestorExp (-(ancestorPhysical (B (L.start+0)) (L.lc+L.vc*0)
      (L.dc+L.ec*0))) L.f‖^2=F i.castSucc :=
    congrArg (fun z : CellL2 => ‖z‖^2) (congrArg₂ (fun W x => ancestorExp W x) Q0 (traces i).1)
  have E1 : ‖ancestorExp (-(ancestorPhysical (B (L.start+T.val)) (L.lc+L.vc*T.val)
      (L.dc+L.ec*T.val))) (L.W.path (terminalTime T))‖^2=F i.succ :=
    congrArg (fun z : CellL2 => ‖z‖^2) (congrArg₂ (fun W x => ancestorExp W x) Q1 (traces i).2)
  rw [E0,E1,dur] at expect
  change F i.succ+X i/pref≤F i.castSucc*Real.exp (Γ₀*k^4*(t i.succ-t i.castSucc)) at expect
  refine expect.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) F0)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΓ (by positivity))
    (by rw [←dur]; exact T.property)

end KS.Stability
