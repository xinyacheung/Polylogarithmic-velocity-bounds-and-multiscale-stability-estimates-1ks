import KS.Stability.JointWalls.ReverseMotherGraph
import KS.Stability.JointWalls.PhysicalRawNorm
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
set_option maxHeartbeats 2000000 in
/-- Physical receiver estimate on the actual affine wall, including the original chronological curvature and both endpoint states. -/
theorem joint_wall_reverse_physical_mother {α g κ : ℝ} (hα : 0<α)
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
    (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) (cert : ∀ i,ObservedAncestorProtection (j i)) (left width o₁ o₂ obs tilt : ℝ)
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
    let B := jointWallPhysicalAncestor j
    let H := fun (t : TimeInterval T) => jointWallRawMother (B (s+t.val)) (l t) (d t) (s+t.val) o₁ o₂ obs tilt k
    let E := fun (t : TimeInterval T) => jointWallReceiverMass (B (s+t.val)) (l t) (d t) (s+t.val) o₁ o₂ obs tilt
    let Z := timeReflection T.val (timeExtend W.ageCurvature)
    let phy := fun r => H (θ r) (W.physicalPath (θ r)) (cellVolterra (Z r)) (Z r)
    Integrable phy (timeMeasure T) ∧ E (initialTime T) (W.physicalPath (initialTime T))+(∫ r,phy r ∂timeMeasure T)/96≤
      E (terminalTime T) f*Real.exp (2*(C+E₀)*k^4*T.val) := by
  obtain ⟨C,m,hC,hm,graph⟩ := joint_wall_reverse_mother_graph hα hg hκ₀ hκ hE
  refine ⟨C,m,hC,hm,?_⟩
  intro V₀ n T φ hφ s l d v e M f W hs hd b c hbc j cert left width o₁ o₂ obs tilt hl hwidth
    E₀ k time x₀ w V h0 hV wθ cap ages hk amp βcap epos collars dom physical θ B H E Z phy
  have G := graph V₀ n W hs hd b c hbc j cert left width o₁ o₂ obs tilt hl hwidth
    E₀ k h0 hV wθ cap ages hk amp βcap epos collars dom physical
  have et (t : TimeInterval T) : s+(timeReverse T t).val=s+T.val-t.val := by change s+(T.val-t.val)=_;ring
  have x (t : TimeInterval T) : l (timeReverse T t)=left+v*(T.val-t.val) := hl _
  have wid (t : TimeInterval T) : d (timeReverse T t)=width+e*(T.val-t.val) := hwidth _
  let ph := fun (t : TimeInterval T) => s+(timeReverse T t).val
  let rs := fun (t : TimeInterval T) => s+T.val-t.val
  let L := fun (t : TimeInterval T) => left+v*(T.val-t.val)
  let D := fun (t : TimeInterval T) => width+e*(T.val-t.val)
  let R := timeReverse T
  have rawEq (t : TimeInterval T) : jointWallRawMother (B (ph t)) (l (R t)) (d (R t)) (ph t) o₁ o₂ obs tilt k =
      jointWallRawMother (B (rs t)) (L t) (D t) (rs t) o₁ o₂ obs tilt k := by
    change jointWallRawMother (B (s+(timeReverse T t).val)) (l (timeReverse T t)) (d (timeReverse T t)) (s+(timeReverse T t).val) _ _ _ _ _ = _
    rw [et t,x t,wid t]
  have massEq (t : TimeInterval T) : jointWallReceiverMass (B (ph t)) (l (R t)) (d (R t)) (ph t) o₁ o₂ obs tilt =
      jointWallReceiverMass (B (rs t)) (L t) (D t) (rs t) o₁ o₂ obs tilt := by
    change jointWallReceiverMass (B (s+(timeReverse T t).val)) (l (timeReverse T t)) (d (timeReverse T t)) (s+(timeReverse T t).val) _ _ _ _ = _
    rw [et t,x t,wid t]
  let cl : ℝ → TimeInterval T := fun r => θ r
  let age := fun r => jointWallRawMother (B (ph (cl r))) (l (R (cl r))) (d (R (cl r))) (ph (cl r)) o₁ o₂ obs tilt k
    (W.agePath (cl r)) (cellVolterra (W.ageCurvature r)) (W.ageCurvature r)
  let en := fun r => jointWallReceiverMass (B (ph (cl r))) (l (R (cl r))) (d (R (cl r))) (ph (cl r)) o₁ o₂ obs tilt (W.agePath (cl r))
  let ageR := fun r => jointWallRawMother (B (rs (cl r))) (L (cl r)) (D (cl r)) (rs (cl r)) o₁ o₂ obs tilt k (W.agePath (cl r)) (cellVolterra (W.ageCurvature r)) (W.ageCurvature r)
  let enR := fun r => jointWallReceiverMass (B (rs (cl r))) (L (cl r)) (D (cl r)) (rs (cl r)) o₁ o₂ obs tilt (W.agePath (cl r))
  have ar : age=ageR := by
    funext r
    exact congrArg (fun op : CellL2 → CellL2 → CellL2 → ℝ => op (W.agePath (cl r)) (cellVolterra (W.ageCurvature r)) (W.ageCurvature r)) (rawEq (cl r))
  have er : en=enR := by
    funext r
    exact congrArg (fun op : CellL2 → ℝ => op (W.agePath (cl r))) (massEq (cl r))
  apply joint_wall_physical_raw_norm W B o₁ o₂ obs tilt k (2*(C+E₀)*k^4*T.val)
  · change IntervalIntegrable age volume 0 T.val
    rw [ar]
    exact G.1
  · change en T.val+(∫ r in 0..T.val,age r)/96≤en 0*Real.exp (2*(C+E₀)*k^4*T.val)
    rw [ar,er]
    exact G.2
end KS.Stability
