import KS.Stability.JointWalls.ReverseRawGraph
import KS.Stability.JointWalls.TwoSignWindow
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
set_option maxHeartbeats 2000000 in
/-- Both signs on a single actual reverse path with the same physical ancestor and two receiver edges. -/
theorem joint_wall_reverse_mother_graph {α g κ : ℝ} (hα : 0<α)
    (hg : 0<g ∧ g<1) (hκ₀ : 0≤κ) (hκ : 2*κ<α) (hE : 0<4/3-α-2*κ) :
    ∃ C m : ℝ,1≤C ∧ 1<m ∧ ∀ (V₀ : ℝ) (n : ℕ)
    {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
    (W : ReverseClampedEvolution φ hφ s l d v e M f) (hs : 0<s) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs))
    (hbc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y=(v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      c t y=e/(2*d (timeReverse T t)))
    (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) (cert : ∀ i,ObservedAncestorProtection (j i)) (left width o₁ o₂ obs tilt : ℝ)
    (hl : ∀ t,l t=left+v*t.val) (hwidth : ∀ t,d t=width+e*t.val)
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
    let B := fun t : TimeInterval T => (⟨fun y => actualAncestorReversePotential j s T.val left width v e (t.val,y),
      by have X : Continuous (fun y : ℝ => ancestorReverseChart s T.val left width v e (t.val,y)) := by unfold ancestorReverseChart;fun_prop
         exact (continuous_finsetSum Finset.univ (fun i _ => (j i).observe_joint_continuous 0 0)).comp X⟩ : C(ℝ,ℝ))
    let l₀ := fun t : TimeInterval T => left+v*(T.val-t.val)
    let w₀ := fun t : TimeInterval T => width+e*(T.val-t.val)
    let a₁ := fun t : TimeInterval T => tilt*(l₀ t-(o₁+obs*(s+T.val-t.val)))
    let a₂ := fun t : TimeInterval T => -tilt*(l₀ t-(o₂+obs*(s+T.val-t.val)))
    let β := fun t : TimeInterval T => tilt*w₀ t
    let L := fun r => normalizedAffineTilt (β (θ r)) (-(a₁ (θ r)))
    let R := fun r => normalizedAffineTilt (-(β (θ r))) (-(a₂ (θ r)))
    let P := fun r => W.agePath (θ r)
    let Z := fun r => W.ageCurvature r
    let J := fun r => (motherJetNorm (L r) (R r) (w₀ (θ r)) k
      (ancestorExp (B (θ r)) (P r)) (ancestorExp (B (θ r)) (cellVolterra (Z r))) (ancestorExp (B (θ r)) (Z r)))^2
    let E := fun r => roughCellPair (fun y => Real.exp (2*(B (θ r) y+L r y))) (P r) (P r)+
      roughCellPair (fun y => Real.exp (2*(B (θ r) y+R r y))) (P r) (P r)
    IntervalIntegrable J volume 0 T.val ∧ E T.val+(∫ r in 0..T.val,J r)/96≤E 0*Real.exp (2*(C+E₀)*k^4*T.val) := by
  obtain ⟨C,m,hC,hm,graph⟩ := joint_wall_reverse_raw_graph hα hg hκ₀ hκ hE
  refine ⟨C,m,hC,hm,?_⟩
  intro V₀ n T φ hφ s l d v e M f W hs hd b c hbc j cert left width o₁ o₂ obs tilt hl hwidth
    E₀ k time x₀ w V h0 hV wθ cap ages hk amp βcap epos collars dom physical
    θ B l₀ w₀ a₁ a₂ β L R P Z J E
  let ψ : C(TimeInterval T,ℝ) := ⟨β,by dsimp only [β,w₀];fun_prop⟩
  let q₁ : C(TimeInterval T,ℝ) := ⟨a₁,by dsimp only [a₁,l₀];fun_prop⟩
  let q₂ : C(TimeInterval T,ℝ) := ⟨a₂,by dsimp only [a₂,l₀];fun_prop⟩
  let wC : C(TimeInterval T,ℝ) := ⟨w₀,by dsimp only [w₀];fun_prop⟩
  have we (t : TimeInterval T) : d (timeReverse T t)=w₀ t := hwidth _
  have Bc : Continuous (fun z : TimeInterval T × ℝ => B z.1 z.2) := by
    have X : Continuous (fun z : TimeInterval T × ℝ => ancestorReverseChart s T.val left width v e (z.1.val,z.2)) := by unfold ancestorReverseChart;fun_prop
    exact (continuous_finsetSum Finset.univ (fun i _ => (j i).observe_joint_continuous 0 0)).comp X
  apply joint_wall_two_sign_window B Bc q₁ q₂ ψ wC (fun t => (hd _).trans_le (we t).le) k
    (2*(C+E₀)*k^4*T.val) P (fun r => cellVolterra (Z r)) Z (reverse_age_path_memLp W)
    (time_volterra_memLp _ (Lp.memLp W.ageCurvature)) (Lp.memLp W.ageCurvature)
  intro S mem
  change S∈({L,R}:Set (ℝ → C(ℝ,ℝ))) at mem
  have single (o γ : ℝ) (gc : |γ|≤k) (U : ℝ → C(ℝ,ℝ))
      (slope : ∀ r y,B (θ r) y+U r y=jointAncestorDaviesPotential j s T.val left width v e o obs γ ((θ r).val,y)) :
      let EQ := fun r (u : CellL2) => roughCellPair (fun y => Real.exp (2*(B (θ r) y+U r y))) u u
      let F := fun r => (k^4*EQ r (P r)+(w₀ (θ r))⁻¹^2*EQ r (cellVolterra (Z r))+(w₀ (θ r))⁻¹^4*EQ r (Z r))/16
      IntervalIntegrable F volume 0 T.val ∧ EQ T.val (P T.val)+(∫ r in 0..T.val,F r)≤EQ 0 (P 0)*Real.exp (2*(C+E₀)*k^4*T.val) := by
    intro EQ F
    have G := graph V₀ n W hs hd b c hbc j cert left width o obs γ hl hwidth
      E₀ k h0 hV wθ cap ages hk amp gc epos collars dom physical T.val ⟨T.property,le_rfl⟩
    have It := (joint_wall_graph_time_data W hs hd j left width o obs γ k).2.2.1
    dsimp only [EQ,F]
    simp only [slope]
    rw [show w₀=(fun t => d (timeReverse T t)) from funext (fun t => (we t).symm)]
    exact ⟨It,G⟩
  rcases mem with h|h
  · subst S
    apply single o₁ tilt βcap
    intro r y
    change B (θ r) y+(tilt*w₀ (θ r)*y- -(a₁ (θ r)))=B (θ r) y+tilt*((x₀ ((θ r).val)+w₀ (θ r)*y)-(o₁+obs*(time ((θ r).val))))
    dsimp only [a₁,l₀,w₀,x₀,time];ring
  · have eq : S=R := h
    subst S
    apply single o₂ (-tilt) (by simpa only [abs_neg] using βcap)
    intro r y
    change B (θ r) y+(-(tilt*w₀ (θ r))*y- -(a₂ (θ r)))=B (θ r) y+(-tilt)*((x₀ ((θ r).val)+w₀ (θ r)*y)-(o₂+obs*(time ((θ r).val))))
    dsimp only [a₂,l₀,w₀,x₀,time];ring
end KS.Stability
