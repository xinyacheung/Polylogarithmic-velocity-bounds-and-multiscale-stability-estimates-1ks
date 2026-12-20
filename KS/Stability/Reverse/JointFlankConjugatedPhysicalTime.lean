import KS.Stability.Reverse.JointFlankWindowSlice
import KS.Stability.Reverse.JointFlankPhysicalTime
import KS.Stability.Reverse.PhysicalTimeAssembly
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem reverse_joint_flank_conjugated_physical_time
    {n : ℕ} {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
    (W : ReverseClampedEvolution φ hφ s l d v e M f) (hs : 0<s) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs))
    (hbc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y=(v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      c t y=e/(2*d (timeReverse T t)))
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (cert : ∀ i,ObservedAncestorProtection (j i)) (left width : ℝ)
    (R : ℝ) (hR : 0<R) {K : ℝ} (hK : 0<K) {r₀ r₁ : ℝ}
    (h₀ : 0≤r₀) (h₁ : r₀<r₁) (hP : 0<1-3*r₁^4/20)
    (hl : ∀ t,l t=left+v*t.val) (hwidth : ∀ t,d t=width+e*t.val)
    (a₀ b₀ c₀ d₀ : ℝ) (ha₀ : 0<a₀) (hab₀ : a₀≤b₀) (hcd : c₀≤d₀)
    (htI : ∀ i t,t∈Icc a₀ b₀ → t∈Icc (j i).a (j i).b)
    (hBuf : ∀ i t,t∈Icc a₀ b₀ → ∀ x∈Icc c₀ d₀,
      x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ))
          ((j i).v-4*(j i).age*((j i).L:ℝ)))
    (a h : ℝ) (ha : 0≤a) (hah : a≤h) (ht : h<T.val)
    (A B δ : ℝ) (hAa : A<a) (hhB : h<B) (hδ : 0<δ)
    (hMap : MapsTo (ancestorReverseChart s T.val left width v e)
      (Icc A B ×ˢ Icc (-δ) (1+δ)) (Ioo a₀ b₀ ×ˢ Ioo c₀ d₀))
    (dom : ∀ r∈Ioc a h,∀ y∈Ioo (0:ℝ) 1,∀ i,ancestorReverseChart s T.val left width v e (r,y)∈(cert i).domain 0 0) :
    let X := ancestorReverseChart s T.val left width v e
    let g := physicalTwoFlankWeight φ hφ R hR K r₀ r₁
    let q := fun z => actualAncestorReverseWeight j s T.val left width v e z/g (X z).1 (X z).2
    let P := fun r => W.agePath (projIcc 0 T.val T.property r)
    let Z := fun r => W.ageCurvature r
    let time := fun r : ℝ => s+T.val-r
    let X₀ := fun r : ℝ => left+v*(T.val-r)
    let w := fun r : ℝ => width+e*(T.val-r)
    let A₀ := fun r x => deriv (fun ξ => ∑ i,(j i).observe 0 0 ξ (time r)) x+deriv (fun ξ => -(Real.log (g (time r) ξ))/2) x
    let Y := fun r x => Real.exp ((∑ i,(j i).observe 0 0 x (time r))+(-(Real.log (g (time r) x))/2))*
      ((Real.sqrt (w r))⁻¹*jetRep (Z r) ((x-X₀ r)/(w r)))
    let form := fun r => ∫ x, -(deriv (deriv (Y r)) x+(A₀ r x)^2*Y r x)^2+
      (2*(A₀ r x*deriv (Y r) x)+deriv (A₀ r) x*Y r x)^2+(deriv (Y r) x)^2-(A₀ r x*Y r x)^2
    let press := fun r => ∫ x,(physicalFiniteSignedWeakPressure j 0 0 (time r,x)+(deriv (fun τ => g τ x) (time r)+physicalKSHeightSlope φ hφ (time r) x*deriv (g (time r)) x)/(2*g (time r) x))*(Y r x)^2
    let density := fun t => 2*(form (time t)+press (time t))
    IntervalIntegrable density volume (time h) (time a) ∧
      roughCellPair (fun y => q (h,y)) (P h) (P h)-
        roughCellPair (fun y => q (a,y)) (P a) (P a)=
        ∫ t in time h..time a,density t := by
  intro X g q P Z time X₀ w A₀ Y form press density
  let F := globalOperatorForce (explicitCurvatureTimeGenerator (d.comp (timeReverse T))
    (fun t => hd (timeReverse T t)) b c) W.ageCurvature
  let R₀ := fun r => roughCellPair (fun y => q (r,y)) (F r) (W.ageCurvature r)
  let R₁ := fun r => roughCellPair (fun y => planeY q (r,y)) (F r) (cellVolterra (W.ageCurvature r))
  let R₂ := fun r => roughCellPair (fun y => planeY (planeY q) (r,y)) (F r) (P r)
  let Rₜ := fun r => roughCellPair (fun y => planeT q (r,y)) (P r) (P r)
  let S := fun r => 2*R₀ r+4*R₁ r+2*R₂ r+Rₜ r
  let D := roughCellPair (fun y => q (h,y)) (P h) (P h)-roughCellPair (fun y => q (a,y)) (P a) (P a)
  have old := reverse_joint_flank_physical_time_energy W hs hd b c hbc j left width R hR hK h₀ h₁ hP hl hwidth
    a₀ b₀ c₀ d₀ ha₀ hab₀ hcd htI hBuf a h ha hah ht A B δ hAa hhB hδ hMap
  have slice := reverse_joint_flank_window_slice W hs hd b c hbc j cert left width R hR hK h₀ h₁ hP hl hwidth
    a₀ b₀ c₀ d₀ ha₀ hab₀ hcd htI hBuf a h ha hah ht A B δ hAa hhB hδ hMap dom
  change IntervalIntegrable S volume a h ∧ D=∫ t in time h..time a,S (time t) at old
  change ∀ᵐ r ∂volume.restrict (Ioc a h),S r=2*(form r+press r) at slice
  apply reverse_physical_time_assembly S density s T.val a h D hah old.1 old.2
  filter_upwards [slice] with r H
  change S r=2*(form (time (time r))+press (time (time r)))
  rw [show time (time r)=r by dsimp only [time]; ring]
  exact H
end KS.Stability
