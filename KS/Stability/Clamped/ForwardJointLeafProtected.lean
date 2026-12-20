import KS.Stability.Clamped.ForwardChildProtection
import KS.Stability.Clamped.ForwardProtectedShell
import KS.Stability.Clamped.ForwardJointLeafWeight
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

set_option maxHeartbeats 1800000 in
/-- Child half of the same weighted shell comparison, including the actual
chronological endpoint and the chronological positive raw-jet integral. -/
theorem actual_forward_joint_leaf_stopped_shell {a g : ℝ} (ha : 0<a) (hg : 0<g ∧ g<1)
    (E₀ : ℝ) (hE₀ : 0≤E₀) :
    ∃ Γ m : ℝ,0≤Γ ∧ 1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {Mc Mm : ℝ}
      (V₀ : ℝ) (n : ℕ) (P : JointWallLeaf φ hφ Mc Mm)
      (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) (cert : ∀ i,ObservedAncestorProtection (j i))
      (obs k pref : ℝ),
      let T := P.duration
      let V := scaleAmplitude V₀ g n
      let time := fun r : ℝ => P.start+T.val-r
      let x₀ := fun r : ℝ => P.lm+P.vm*(T.val-r)
      let w := fun r : ℝ => P.dm+P.em*(T.val-r)
      let Anc := jointWallPhysicalAncestor j
      let B := fun r => -ancestorPhysical (Anc (P.start+r))
        (movingWall P.lc P.vc r) (movingWall P.dc P.ec r)
      0<P.start → (∀ r∈Icc 0 T.val,0<P.dc+P.ec*r ∧ 0<P.dm+P.em*r) →
      (∀ r∈Icc 0 T.val,P.lm+P.vm*r≤P.lc+P.vc*r ∧
        P.lc+P.vc*r+(P.dc+P.ec*r)≤P.lm+P.vm*r+(P.dm+P.em*r)) →
      1≤V₀ → m≤V → 1≤k → k^3=2*V → 192≤pref →
      (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+a))) →
      (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) →
      (∀ i,1≤(j i).age) →
      (    (∀ a h,0<a → a<h → h<T.val → ∃ a₀ b₀ c₀ d₀ A B δ : ℝ,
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
      MemLp (P.weightedChild Anc) 2 (timeMeasure T) ∧
      ‖ancestorExp (B T.val) (P.W.path (terminalTime T))‖^2+
        (∫ r,((P.weightedChild Anc) r)^2 ∂timeMeasure T)/pref≤
        ‖ancestorExp (B 0) P.f‖^2*Real.exp (Γ*k^4*T.val) := by
  obtain ⟨Γ,m,hΓ,hm,Shell⟩ := actual_forward_protected_ancestor_shell ha hg E₀ hE₀
  refine ⟨Γ,m,hΓ,hm,?_⟩
  intro φ hφ Mc Mm V₀ n P j cert obs k pref T V time x₀ w Anc B hs wide nest h0 hV hk amp hp θ cap ages protect
  obtain ⟨MC,MD,MP⟩ := protect
  obtain ⟨CC,CD,CP⟩ := actual_forward_child_protected_domains j cert P.start T.val P.lc P.dc P.vc P.ec
    P.lm P.dm P.vm P.em V E₀ wide nest
    (by intro a h ha hah ht;obtain ⟨a₀,b₀,c₀,d₀,A,B',δ,p,q,f,g,Aa,hB,dp,hm⟩ := MC a h ha hah ht
        exact ⟨a₀,b₀,c₀,d₀,A,B',δ,⟨p,q,f,g⟩,Aa,hB,dp,hm⟩) MD
    (fun r hr x hx => ⟨(MP r hr x hx).1,(MP r hr x hx).2.2⟩)
  let l := affineWall T P.lc P.vc
  let d := affineWall T P.dc P.ec
  have hd (t : TimeInterval T) : 0<d t := (wide t.val t.property).1
  obtain ⟨b,c,hbc⟩ := clamped_lower_coefficients φ hφ P.start hs l d hd P.vc P.ec
  have ready := Shell V₀ n P.W hs hd b c hbc j cert P.lc P.dc k pref (fun _ => rfl) (fun _ => rfl)
    h0 hV hk amp hp θ cap ages
    (by intro a h ha hah ht
        obtain ⟨a₀,b₀,c₀,d₀,A,B',δ,⟨p,q,f,g⟩,Aa,hB,dp,hm⟩ := CC a h ha hah ht
        exact ⟨a₀,b₀,c₀,d₀,A,B',δ,p,q,f,g,Aa,hB,dp,hm⟩) CD CP
  let τ := projIcc 0 T.val T.property
  let X := fun r =>
    let b' := B (τ r).val
    childJetNorm (d (τ r)) (ancestorExp b' (P.W.path (τ r)))
      (ancestorExp b' (cellVolterra (P.W.curvature r))) (ancestorExp b' (P.W.curvature r))
  let E := fun r => roughCellPair
    (fun y => actualAncestorForwardWeight j P.start P.lc P.dc P.vc P.ec ((τ r).val,y))
    (P.W.path (τ r)) (P.W.path (τ r))
  change MemLp X 2 (timeMeasure T) ∧
    ∀ b∈Icc 0 T.val,E b+(∫ r in 0..b,(X r)^2/pref)≤E 0*Real.exp ((Γ*k^4)*b) at ready
  have same (r : ℝ) (hr : r∈Ioc 0 T.val) : X r=P.weightedChild Anc r := by
    have H : (τ r).val=r := congrArg Subtype.val (projIcc_of_mem T.property (mem_Icc_of_Ioc hr))
    change childJetNorm (d (τ r)) (ancestorExp (B (τ r).val) _) _ _=
      childJetNorm (d (τ r)) (ancestorExp (B r) _) _ _
    rw [H]
  have equal : X=ᵐ[timeMeasure T] P.weightedChild Anc :=
    (ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioc (a:=(0:ℝ)) (b:=T.val))).mono same
  refine ⟨ready.1.ae_eq equal,actual_forward_joint_leaf_closed_of_chart j P (Γ*k^4) pref ?_⟩
  have J := ready.2 T.val ⟨T.property,le_rfl⟩
  have reps (r : ℝ) (hr : r∈Icc 0 T.val) : (τ r).val=r :=
    congrArg Subtype.val (projIcc_of_mem T.property hr)
  have ex (r : ℝ) (hr : r∈Icc 0 T.val) :
      E r=roughCellPair (fun y => actualAncestorForwardWeight j P.start P.lc P.dc P.vc P.ec (r,y))
        (P.W.path (τ r)) (P.W.path (τ r)) := by
    unfold E
    rw [reps r hr]
  rw [ex 0 ⟨le_rfl,T.property⟩, ex T.val ⟨T.property,le_rfl⟩,
    intervalIntegral.integral_of_le T.property] at J
  rw [intervalIntegral.integral_of_le T.property]
  have ie : (∫ r,(X r)^2/pref ∂timeMeasure T)=
      ∫ r,((P.weightedChild Anc) r)^2/pref ∂timeMeasure T :=
    integral_congr_ae (equal.mono (fun r h => by
      change (X r)^2/pref=((P.weightedChild Anc) r)^2/pref
      rw [h]))
  rw [ie] at J
  exact J

end KS.Stability
