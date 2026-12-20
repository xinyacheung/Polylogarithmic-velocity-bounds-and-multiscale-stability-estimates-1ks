import KS.Stability.JointWalls.GraphTimeData
import KS.Stability.JointWalls.InteriorBalance
import KS.Stability.JointWalls.GraphInitialMass
import KS.Stability.JointWalls.TiltedTimeBalance
import KS.Stability.JointWalls.RawGraphSlice
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
set_option maxHeartbeats 2000000 in
/-- Closed age-window dissipation for the actual reverse KS evolution with
the complete ancestor weight and a moving, signed Davies tilt. -/
theorem joint_wall_reverse_raw_graph {α g κ : ℝ} (hα : 0<α)
    (hg : 0<g ∧ g<1) (hκ₀ : 0≤κ) (hκ : 2*κ<α) (hE : 0<4/3-α-2*κ) :
    ∃ C m : ℝ,1≤C ∧ 1<m ∧ ∀ (V₀ : ℝ) (n : ℕ)
    {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
    (W : ReverseClampedEvolution φ hφ s l d v e M f) (_hs : 0<s) (_hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs))
    (_hbc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y=(v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      c t y=e/(2*d (timeReverse T t)))
    (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) (cert : ∀ i,ObservedAncestorProtection (j i)) (left width o obs tilt : ℝ)
    (_hl : ∀ t,l t=left+v*t.val) (_hwidth : ∀ t,d t=width+e*t.val)
    (E₀ k : ℝ),
    let time := fun r : ℝ => s+T.val-r
    let x₀ := fun r : ℝ => left+v*(T.val-r)
    let w := fun r : ℝ => width+e*(T.val-r)
    let V := scaleAmplitude V₀ g n
    1≤V₀ → m≤V → (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+α))) →
    (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) → (∀ i,1≤(j i).age) →
    1≤k → k^3=2*V → |tilt|≤k → 0≤E₀ →
    (∀ a h,0<a → a<h → h<T.val → ∃ a₀ b₀ c₀ d₀ A B δ : ℝ,
      0<a₀ ∧ a₀≤b₀ ∧ (∀ i t,t∈Icc a₀ b₀ → t∈Icc (j i).a (j i).b) ∧
      (∀ i t,t∈Icc a₀ b₀ → ∀ x∈Icc c₀ d₀,
        x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈Ioo ((j i).u+4*(j i).age*((j i).L:ℝ))
          ((j i).v-4*(j i).age*((j i).L:ℝ))) ∧ A<a ∧ h<B ∧ 0<δ ∧
      MapsTo (ancestorReverseChart s T.val left width v e)
        (Icc A B ×ˢ Icc (-δ) (1+δ)) (Ioo a₀ b₀ ×ˢ Ioo c₀ d₀)) →
    (∀ r∈Ioo (0:ℝ) T.val,∀ y∈Ioo (0:ℝ) 1,∀ i,
      ancestorReverseChart s T.val left width v e (r,y)∈(cert i).domain 0 0) →
    (∀ r∈Ioo (0:ℝ) T.val,∀ x∈Ioo (x₀ r) (x₀ r+w r),
      (∃ p₀,ProtectedActualFootPast φ hφ p₀ (time r) x V) ∧
      |physicalKSHeightSlope φ hφ (time r) x-obs|≤k^3 ∧ ∀ i,
        let z := x-(j i).speed*(time r-(j i).epoch)
        |physicalKSHeightLinearTerm φ hφ (time r) ((j i).finiteLeft (time r) z+(j i).speed*(time r-(j i).epoch))|≤E₀ ∧
        |physicalKSHeightLinearTerm φ hφ (time r) ((j i).finiteRight (time r) z+(j i).speed*(time r-(j i).epoch))|≤E₀) →
    let θ := projIcc 0 T.val T.property
    let q := fun r y => Real.exp (2*jointAncestorDaviesPotential j s T.val left width v e o obs tilt ((θ r).val,y))
    let P := fun r => W.agePath (θ r)
    let E := fun r => roughCellPair (q r) (P r) (P r)
    let vwh := fun r => d (timeReverse T (θ r))
    let D := fun r => (k^4*E r+(vwh r)⁻¹^2*roughCellPair (q r) (cellVolterra (W.ageCurvature r)) (cellVolterra (W.ageCurvature r))+
        (vwh r)⁻¹^4*roughCellPair (q r) (W.ageCurvature r) (W.ageCurvature r))/16
    ∀ h∈Icc (0:ℝ) T.val,E h+(∫ r in 0..h,D r)≤E 0*Real.exp (2*(C+E₀)*k^4*h) := by
  obtain ⟨C,m,hC,hm,Slice⟩ := joint_wall_raw_graph_slice hα hg hκ₀ hκ hE
  refine ⟨C,m,hC,hm,?_⟩
  intro V₀ n T φ hφ s l d v e M f W hs hd b c hbc j cert left width o obs tilt hl hwidth
    E₀ k time x₀ w V h0 hV wθ cap ages hk amp βcap epos collars dom physical θ q P E vwh D
  obtain ⟨trace,iE,iD,dpos⟩ := joint_wall_graph_time_data W hs hd j left width o obs tilt k
  apply joint_wall_interior_balance E D s T.val (2*(C+E₀)*k^4) T.property
    (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (zero_le_one.trans hC) epos)) (by positivity)) trace iE iD dpos (joint_wall_graph_initial_mass W hs hd j left width o obs tilt k)
  intro a h ha ah ht
  obtain ⟨a₀,b₀,c₀,d₀,A,B,δ,ha₀,hab₀,htI,hBuf,hAa,hhB,hδ,hMap⟩ := collars a h ha ah ht
  have src (r : ℝ) (hr : r∈Ioc a h) : r∈Ioo (0:ℝ) T.val := ⟨ha.trans hr.1,hr.2.trans_lt ht⟩
  have core := joint_wall_tilted_time_balance W hs hd b c hbc j cert left width o obs tilt hl hwidth
    a₀ b₀ c₀ d₀ ha₀ hab₀ htI hBuf a h ha.le ah.le ht A B δ hAa hhB hδ hMap
    (fun r hr => dom r (src r hr))
  let Z := fun r => W.ageCurvature r
  let A₀ := fun r x => deriv (fun ξ => ∑ i,(j i).observe 0 0 ξ (time r)) x+tilt
  let Y := fun r x => Real.exp ((∑ i,(j i).observe 0 0 x (time r))+tilt*(x-(o+obs*time r)))*
    ((Real.sqrt (w r))⁻¹*jetRep (Z r) ((x-x₀ r)/(w r)))
  let form := fun r => ∫ x, -(deriv (deriv (Y r)) x+(A₀ r x)^2*Y r x)^2+
    (2*(A₀ r x*deriv (Y r) x)+deriv (A₀ r) x*Y r x)^2+(deriv (Y r) x)^2-(A₀ r x*Y r x)^2
  let press := fun r => ∫ x,(physicalFiniteSignedWeakPressure j 0 0 (time r,x)-tilt*(physicalKSHeightSlope φ hφ (time r) x-obs))*(Y r x)^2
  let density := fun t => 2*(form (time t)+press (time t))
  let q₀ := fun (r y : ℝ) => Real.exp (2*jointAncestorDaviesPotential j s T.val left width v e o obs tilt (r,y))
  have proj (r : ℝ) (hr : r∈Icc 0 T.val) : (θ r).val=r := congrArg Subtype.val (projIcc_of_mem T.property hr)
  have weight (r : ℝ) (hr : r∈Icc 0 T.val) : q r=q₀ r := by dsimp only [q,q₀];rw [proj r hr]
  change IntervalIntegrable density volume (time h) (time a) ∧
    roughCellPair (q₀ h) (P h) (P h)-roughCellPair (q₀ a) (P a) (P a)=∫ t in time h..time a,density t at core
  refine ⟨density,core.1,?_,?_⟩
  · dsimp only [E];rw [weight h ⟨(ha.trans ah).le,ht.le⟩,weight a ⟨ha.le,(ah.trans ht).le⟩];exact core.2
  have jets := W.toCurvaturePath.zero_trace_jet
  have sub : Ioc a h⊆Ioc 0 T.val := Ioc_subset_Ioc ha.le ht.le
  filter_upwards [ae_mono (Measure.restrict_mono_set (μ:=volume) sub) jets,
    ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioc (a:=a) (b:=h))] with r hj hr
  have ir := src r hr
  have wr : vwh r=w r := (hwidth _).trans (by change width+e*(T.val-(θ r).val)=_;rw [proj r (mem_Icc_of_Ioo ir)])
  have wpos : 0<w r := wr ▸ hd _
  have geo (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : (time r,x₀ r+w r*y)∈Ioo a₀ b₀ ×ˢ Ioo c₀ d₀ :=
    hMap (x:=(r,y)) ⟨⟨(hAa.trans hr.1).le,hr.2.trans hhB.le⟩,⟨by linarith [hy.1],by linarith [hy.2]⟩⟩
  have ti := mem_Icc_of_Ioo (geo 0 (by constructor <;> norm_num)).1
  have buf (i : Fin (n+1)) (x : ℝ) (hx : x∈Icc (x₀ r) (x₀ r+w r)) :
      x+0*(time r-0)-(j i).speed*(time r-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)) := by
    have y₁ : (x-x₀ r)/w r∈Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hx.1) wpos.le,
      (div_le_iff₀ wpos).mpr (by linarith [hx.2])⟩
    have inx := (geo _ y₁).2
    rw [show x₀ r+w r*((x-x₀ r)/w r)=x by field_simp [wpos.ne'];ring] at inx
    exact hBuf i _ ti x (mem_Icc_of_Ioo inx)
  have raw := Slice V₀ n φ hφ j hj (time r) (x₀ r) (w r) o obs tilt E₀ k
    (ha₀.trans_le ti.1) wpos h0 hV wθ cap (fun i => htI i _ ti) buf ages
    (fun x hx => (physical r ir x hx).1) hk amp βcap epos
    (fun x hx => (physical r ir x hx).2.1) (fun x hx => (physical r ir x hx).2.2)
  rw [show s+T.val-r=time r from rfl,show density (time r)=2*(form r+press r) by
    dsimp only [density];rw [show time (time r)=r by dsimp only [time];ring]]
  dsimp only [D,E]
  rw [weight r (mem_Icc_of_Ioo ir),wr]
  let N := k^4*roughCellPair (q₀ r) (P r) (P r)+(w r)⁻¹^2*roughCellPair (q₀ r) (cellVolterra (Z r)) (cellVolterra (Z r))+
    (w r)⁻¹^4*roughCellPair (q₀ r) (Z r) (Z r)
  change form r+press r+N/32≤(C+E₀)*k^4*roughCellPair (q₀ r) (P r) (P r) at raw
  change 2*(form r+press r)+N/16≤2*(C+E₀)*k^4*roughCellPair (q₀ r) (P r) (P r)
  linarith only [raw]
end KS.Stability
