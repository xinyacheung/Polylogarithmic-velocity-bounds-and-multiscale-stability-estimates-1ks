import KS.Stability.Clamped.ForwardAncestorShell
import KS.Stability.Clamped.ForwardWindowSlice
import KS.Stability.Clamped.ForwardAncestorIntegrated
import KS.Stability.Clamped.ForwardActualRawGraphSlice
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

set_option maxHeartbeats 2200000 in
/-- Uniform forward raw shell in a true affine protected wall segment.
The coefficient and stopping threshold are selected before the background,
the ancestor list, the segment and its actual solution. -/
theorem actual_forward_protected_ancestor_shell
    {a₁ g : ℝ} (ha₁ : 0<a₁) (hg : 0<g ∧ g<1)
    (E₀ : ℝ) (hE₀ : 0≤E₀) :
    ∃ Γ m : ℝ,0≤Γ ∧ 1<m ∧ ∀ (V₀ : ℝ) (n : ℕ)
    {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
    (W : ClampedEvolution φ hφ s l d v e M f) (_hs : 0<s) (_hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs))
    (_hc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y= -(v+e*y.val-physicalKSHeightSlope φ hφ (s+t.val) (l t+d t*y.val))/d t ∧
      c t y=deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y.val)-e/(2*d t))
    (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ)
    (cert : ∀ i,ObservedAncestorProtection (j i))
    (left width k ℘ : ℝ)
    (_hl : ∀ t,l t=left+v*t.val) (_hwidth : ∀ t,d t=width+e*t.val),
    let time := fun r : ℝ => s+r
    let x₀ := fun r : ℝ => left+v*r
    let w₀ := fun r : ℝ => width+e*r
    let V := scaleAmplitude V₀ g n
    1≤V₀ → m≤V → 1≤k → k^3=2*V → 192≤℘ →
    (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+a₁))) →
    (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) →
    (∀ i,1≤(j i).age) →
    (∀ a h,0<a → a<h → h<T.val → ∃ a₀ b₀ c₀ d₀ A B δ : ℝ,
      0<a₀ ∧ a₀≤b₀ ∧ (∀ i t,t∈Icc a₀ b₀ → t∈Icc (j i).a (j i).b) ∧
      (∀ i t,t∈Icc a₀ b₀ → ∀ x∈Icc c₀ d₀,
        x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈Ioo ((j i).u+4*(j i).age*((j i).L:ℝ))
          ((j i).v-4*(j i).age*((j i).L:ℝ))) ∧ A<a ∧ h<B ∧ 0<δ ∧
      MapsTo (ancestorForwardChart s left width v e)
        (Icc A B ×ˢ Icc (-δ) (1+δ)) (Ioo a₀ b₀ ×ˢ Ioo c₀ d₀)) →
    (∀ r∈Ioo (0:ℝ) T.val,∀ y∈Ioo (0:ℝ) 1,∀ i,
      ancestorForwardChart s left width v e (r,y)∈(cert i).domain 0 0) →
    (∀ r∈Ioo (0:ℝ) T.val,∀ x∈Ioo (x₀ r) (x₀ r+w₀ r),
      (∃ p₀,ProtectedActualFootPast φ hφ p₀ (time r) x V) ∧ ∀ i,
        let z := x-(j i).speed*(time r-(j i).epoch)
        |physicalKSHeightLinearTerm φ hφ (time r) ((j i).finiteLeft (time r) z+(j i).speed*(time r-(j i).epoch))|≤E₀ ∧
        |physicalKSHeightLinearTerm φ hφ (time r) ((j i).finiteRight (time r) z+(j i).speed*(time r-(j i).epoch))|≤E₀) →
    let θ := projIcc 0 T.val T.property
    let B := fun z => -actualAncestorForwardPotential j s left width v e z
    let q := fun r y => Real.exp (2*B ((θ r).val,y))
    let P := fun r => W.path (θ r)
    let w := fun r => d (θ r)
    let E := fun r => roughCellPair (q r) (P r) (P r)
    let X := fun r =>
      let S := actualAncestorForwardExponent j s left width v e (θ r).val
      childJetNorm (w r) (ancestorExp S (P r))
        (ancestorExp S (cellVolterra (W.curvature r))) (ancestorExp S (W.curvature r))
    MemLp X 2 (timeMeasure T) ∧
    ∀ b∈Icc 0 T.val,E b+(∫ r in 0..b,(X r)^2/℘)≤E 0*Real.exp ((Γ*k^4)*b) := by
  obtain ⟨Γ,m,hΓ,hm,Slice⟩ := actual_forward_protected_raw_graph_slice ha₁ hg E₀ hE₀
  refine ⟨Γ,m,hΓ,hm,?_⟩
  intro V₀ n T φ hφ s l d v e M f W hs hd b c hc j cert left width k ℘ hl hwidth time x₀ w₀ V h0 hV hk amp h℘ θj cap ages collar dom past
    θ B q P w E X
  apply actual_forward_ancestor_shell_of_interior W hs hd j left width k Γ hΓ ℘ hk h℘
  intro a h ha hah ht
  obtain ⟨a₀,b₀,c₀,d₀,A,B',δ,ha₀,hab₀,htI,hBuf,hAa,hhB,hδ,hMap⟩ := collar a h ha hah ht
  have inside (r : ℝ) (hr : r∈Ioc a h) : r∈Ioo (0:ℝ) T.val :=
    ⟨ha.trans hr.1,hr.2.trans_lt ht⟩
  have sig := actual_forward_window_slice W hs hd b c hc j cert left width hl hwidth a₀ b₀ c₀ d₀
    ha₀ hab₀ htI hBuf a h ha.le hah.le ht A B' δ hAa hhB hδ hMap
    (fun r hr => dom r (inside r hr))
  let Q := actualAncestorForwardWeight j s left width v e
  let F := globalOperatorForce (explicitCurvatureTimeGenerator d hd b c) W.curvature
  let J : ℝ → ℝ := fun r =>
    2*roughCellPair (fun y => Q (r,y)) (F r) (W.curvature r)+
    4*roughCellPair (fun y => planeY Q (r,y)) (F r) (cellVolterra (W.curvature r))+
    2*roughCellPair (fun y => planeY (planeY Q) (r,y)) (F r) (P r)+
    roughCellPair (fun y => planeT Q (r,y)) (P r) (P r)
  have I := actual_forward_ancestor_integrated_energy W hs hd b c hc j left width hl hwidth
    a₀ b₀ c₀ d₀ ha₀ hab₀ htI hBuf a h ha.le hah.le ht A B' δ hAa hhB hδ hMap
  have eq (r : ℝ) (hr : r∈Icc 0 T.val) : q r=fun y => Q (r,y) := by
    funext y
    have rr : (θ r).val=r := congrArg Subtype.val (projIcc_of_mem T.property hr)
    change Real.exp (2*B ((θ r).val,y))=Real.exp (2*B (r,y))
    rw [rr]
  refine ⟨J,I.1,?_,?_⟩
  · change (roughCellPair (q h) (P h) (P h)) - (roughCellPair (q a) (P a) (P a)) = (∫ r in a..h,J r)
    rw [eq h ⟨ha.le.trans hah.le,ht.le⟩,eq a ⟨ha.le,hah.le.trans ht.le⟩]
    exact I.2
  have sub : Ioc a h ⊆ Ioc (0:ℝ) T.val := fun r hr => ⟨(inside r hr).1,(inside r hr).2.le⟩
  have zjet := ae_mono (Measure.restrict_mono_set (μ:=volume) sub) (clamped_curvature_zero_trace_jet W)
  filter_upwards [sig,zjet,ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioc (a:=a) (b:=h))] with r rate jet hr
  have rr := mem_Icc_of_Ioo (inside r hr)
  have rθ : (θ r).val=r := congrArg Subtype.val (projIcc_of_mem T.property rr)
  have dw : w r=w₀ r := (hwidth (θ r)).trans (by rw [rθ])
  have wp : 0<w₀ r := dw ▸ hd (θ r)
  have cover (y : ℝ) (hy : y∈Icc (0:ℝ) 1) :
      (time r,x₀ r+w₀ r*y)∈Ioo a₀ b₀ ×ˢ Ioo c₀ d₀ :=
    hMap (x:=(r,y)) ⟨⟨(hAa.trans hr.1).le,hr.2.trans hhB.le⟩,⟨by linarith [hy.1],by linarith [hy.2]⟩⟩
  have tt := mem_Icc_of_Ioo (cover 0 (by constructor <;> norm_num)).1
  have buf (i : Fin (n+1)) (x : ℝ) (hx : x∈Icc (x₀ r) (x₀ r+w₀ r)) :
    x+0*(time r-0)-(j i).speed*(time r-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)) := by
    have y₁ : (x-x₀ r)/w₀ r∈Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hx.1) wp.le,
      (div_le_iff₀ wp).mpr (by linarith [hx.2])⟩
    have H := (cover _ y₁).2
    rw [show x₀ r+w₀ r*((x-x₀ r)/w₀ r)=x by field_simp [wp.ne'];ring] at H
    exact hBuf i _ tt x (mem_Icc_of_Ioo H)
  have S := Slice V₀ n φ hφ j jet (time r) (x₀ r) (w₀ r) k
    (add_pos_of_pos_of_nonneg hs (inside r hr).1.le) wp h0 hV hk amp θj cap
    (fun i => htI i _ tt) buf ages (fun x hx => (past r (inside r hr) x hx).1)
    (fun x hx => (past r (inside r hr) x hx).2)
  change J r = _ at rate
  rw [rate]
  change _+(k^4*E r+(w r)⁻¹^2*roughCellPair (q r) _ _+
    (w r)⁻¹^4*roughCellPair (q r) _ _)/16 ≤ (Γ*k^4)*E r
  rw [dw]
  unfold E
  rw [eq r rr]
  exact S

end KS.Stability
