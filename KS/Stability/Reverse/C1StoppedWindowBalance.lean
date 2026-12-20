import KS.Stability.Reverse.ActualWallFromMap
import KS.Stability.Reverse.EvolutionDeepRate
import KS.Stability.Reverse.C1CanonicalSlice
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem reverse_c1_stopped_window_balance {α g κ c₁ σ : ℝ} (hα : 0<α)
    (hg : 0<g ∧ g<1) (hκ : 2*κ<α) (hE : 0<4/3-α-2*κ)
    (h₁ : α+2*κ<4*c₁/3) (h₃ : α+2*κ+8*c₁<27*σ) :
    ∃ m : ℝ,1<m ∧ ∀ (n : ℕ) {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
    (W : ReverseClampedEvolution φ hφ s l d v e M f) (_hs : 0<s) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs))
    (_hbc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y=(v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      c t y=e/(2*d (timeReverse T t)))
    (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) (cert : ∀ i,ObservedAncestorProtection (j i)) (left width : ℝ)
    (_hl : ∀ t,l t=left+v*t.val) (_hwidth : ∀ t,d t=width+e*t.val)
    (a₀ b₀ c₀ d₀ : ℝ) (_ha₀ : 0<a₀) (_hab₀ : a₀≤b₀)
    (_htI : ∀ i t,t∈Icc a₀ b₀ → t∈Icc (j i).a (j i).b)
    (_hBuf : ∀ i t,t∈Icc a₀ b₀ → ∀ x∈Icc c₀ d₀,
      x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ))
          ((j i).v-4*(j i).age*((j i).L:ℝ)))
    (a h : ℝ) (_ha : 0≤a) (_hah : a≤h) (_ht : h<T.val)
    (A B δ : ℝ) (_hAa : A<a) (_hhB : h<B) (_hδ : 0<δ)
    (_hMap : MapsTo (ancestorReverseChart s T.val left width v e)
      (Icc A B ×ˢ Icc (-δ) (1+δ)) (Ioo a₀ b₀ ×ˢ Ioo c₀ d₀))
    (_dom : ∀ r∈Ioc a h,∀ y∈Ioo (0:ℝ) 1,∀ i,ancestorReverseChart s T.val left width v e (r,y)∈(cert i).domain 0 0)
    (V₀ E : ℝ) (_hER : 0≤E) (_hV₀ : 1≤V₀) (_hV : m≤scaleAmplitude V₀ g n)
    (_wθ : ∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+α)))
    (_cap : ∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val)
    (_ages : ∀ i,1≤(j i).age) (_last : ((j (Fin.last n)).L : ℝ)=scaleAmplitude V₀ g n),
    let q := actualAncestorReverseWeight j s T.val left width v e
    let F := globalOperatorForce (explicitCurvatureTimeGenerator (d.comp (timeReverse T))
      (fun t => hd (timeReverse T t)) b c) W.ageCurvature
    let P := fun r => W.agePath (projIcc 0 T.val T.property r)
    let R₀ := fun r => roughCellPair (fun y => q (r,y)) (F r) (W.ageCurvature r)
    let R₁ := fun r => roughCellPair (fun y => planeY q (r,y)) (F r) (cellVolterra (W.ageCurvature r))
    let R₂ := fun r => roughCellPair (fun y => planeY (planeY q) (r,y)) (F r) (P r)
    let Rₜ := fun r => roughCellPair (fun y => planeT q (r,y)) (P r) (P r)
    let S := fun r => 2*R₀ r+4*R₁ r+2*R₂ r+Rₜ r
    let Z := fun r => W.ageCurvature r
    let time := fun r : ℝ => s+T.val-r
    let X₀ := fun r : ℝ => left+v*(T.val-r)
    let w := fun r : ℝ => width+e*(T.val-r)
    let Y := fun r x => Real.exp (∑ i,(j i).observe 0 0 x (time r))*
      ((Real.sqrt (w r))⁻¹*jetRep (Z r) ((x-X₀ r)/(w r)))
    let V := scaleAmplitude V₀ g n
    let Δ := fun r x => ∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 (time r)) x)^2
    let G := fun r x => ∑ i,(j i).θ/2*((j i).observedGeometry 0 0 (time r) x)
    let G₀ := fun r x => (j (Fin.last n)).θ/2*((j (Fin.last n)).observedGeometry 0 0 (time r) x)
    let energy := fun r => roughCellPair (fun y => q (r,y)) (P r) (P r)
    let bound := fun r => (∫ x,deriv (physicalKSHeightSlope φ hφ (time r)) x*(Y r x)^2)/2-
      (1/4:ℝ)*(∫ x,(deriv (deriv (Y r)) x)^2)-(∫ x,Δ r x*(Y r x)^2)/8-
      ((∫ x,G r x*(Y r x)^2)-(∫ x,G₀ r x*(Y r x)^2))+
      (4-V^(4/3-α-2*κ)/256+E*V^(-2/3-α))*energy r
    (∀ᵐ r ∂volume.restrict (Ioc a h),
      (∀ x∈Ioo (X₀ r) (X₀ r+w r),∃ k,ProtectedActualFootPast φ hφ k (time r) x V) ∧
      (∀ x∈Ioo (X₀ r) (X₀ r+w r),(j (Fin.last n)).age*V^(2-κ)/2≤(j (Fin.last n)).bareObservation 0 0 (time r) x) ∧
      (∀ x∈Ioo (X₀ r) (X₀ r+w r),∀ i,
        let u := x-(j i).speed*(time r-(j i).epoch)
        |physicalKSHeightLinearTerm φ hφ (time r) ((j i).finiteLeft (time r) u+(j i).speed*(time r-(j i).epoch))|≤E ∧
        |physicalKSHeightLinearTerm φ hφ (time r) ((j i).finiteRight (time r) u+(j i).speed*(time r-(j i).epoch))|≤E)) →
    (∀ᵐ r ∂volume.restrict (Ioc a h),S r≤2*bound r) ∧
    ∀ up : ℝ → ℝ,IntervalIntegrable up volume a h →
      (∀ᵐ r ∂volume.restrict (Ioc a h),bound r≤up r) →
      energy h-energy a≤2*∫ t in time h..time a,up (time t) := by
  obtain ⟨m,hm,pay⟩ := reverse_c1_canonical_slice hα hg hκ hE h₁ h₃
  refine ⟨m,hm,?_⟩
  intro n T φ hφ s l d v e M f W hs hd b c hbc j cert left width hl hwidth a₀ b₀ c₀ d₀ ha₀ hab₀ htI hBuf
    a h ha hah ht A B δ hAa hhB hδ hMap dom V₀ E hER hV₀ hV wθ cap ages last
    q F P R₀ R₁ R₂ Rₜ S Z time X₀ w Y V Δ G G₀ energy bound feet
  have slice := reverse_actual_window_slice W hs hd b c hbc j cert left width hl hwidth a₀ b₀ c₀ d₀
    ha₀ hab₀ htI hBuf a h ha hah ht A B δ hAa hhB hδ hMap dom
  have sub : Ioc a h ⊆ Ioc (0:ℝ) T.val := fun _ hr => ⟨ha.trans_lt hr.1,hr.2.trans ht.le⟩
  have jets := ae_mono (Measure.restrict_mono_set (μ := volume) sub) W.toCurvaturePath.zero_trace_jet
  have paid : ∀ᵐ r ∂volume.restrict (Ioc a h),S r≤2*bound r := by
    filter_upwards [slice,jets,feet,ae_restrict_mem (μ := (volume:Measure ℝ)) (measurableSet_Ioc (a := a) (b := h))] with r Eslot J geo hr
    have facts := reverse_actual_wall_from_map s v e j left width l d hd hl hwidth a₀ b₀ c₀ d₀ ha₀ hab₀ htI hBuf
      a h ha hah ht A B δ hAa hhB hδ hMap r hr
    obtain ⟨tpos,wpos,ts,buf⟩ := facts
    have deep := pay V₀ n φ hφ j J (time r) (X₀ r) (w r) E tpos wpos hER hV₀ hV wθ cap ts buf ages last geo.1 geo.2.1 geo.2.2
    have qe (y : ℝ) : q (r,y)=Real.exp (2*∑ i,(j i).observe 0 0 (X₀ r+w r*y) (time r)) := rfl
    have en : roughCellPair (fun y => Real.exp (2*∑ i,(j i).observe 0 0 (X₀ r+w r*y) (time r))) (P r) (P r)=energy r := rfl
    let A₀ := deriv (fun x => ∑ i,(j i).observe 0 0 x (time r))
    let sp := ∫ x, -(deriv (deriv (Y r)) x+(A₀ x)^2*Y r x)^2+
      (2*(A₀ x*deriv (Y r) x)+deriv A₀ x*Y r x)^2+(deriv (Y r) x)^2-(A₀ x*Y r x)^2
    let pr := ∫ x,physicalFiniteSignedWeakPressure j 0 0 (time r,x)*(Y r x)^2
    change S r=2*(sp+pr) at Eslot
    change sp+pr≤bound r at deep
    exact Eslot.le.trans (mul_le_mul_of_nonneg_left deep (by norm_num))
  refine ⟨paid,?_⟩
  intro up hi over
  have bal := reverse_actual_physical_time_energy W hs hd b c hbc j left width hl hwidth a₀ b₀ c₀ d₀
    ha₀ hab₀ htI hBuf a h ha hah ht A B δ hAa hhB hδ hMap
  change IntervalIntegrable S volume a h ∧ energy h-energy a=∫ t in time h..time a,S (time t) at bal
  have flip (F : ℝ → ℝ) : (∫ t in time h..time a,F (time t))=∫ r in a..h,F r := by
    have Q := intervalIntegral.integral_comp_sub_left (a := time h) (b := time a) F (s+T.val)
    have inv (r : ℝ) : s+T.val-time r=r := by dsimp only [time];ring
    simpa only [inv] using Q
  rw [bal.2,flip S,flip up,←intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_of_le hah,intervalIntegral.integral_of_le hah]
  apply integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le hah).1 bal.1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hah).1 (hi.const_mul 2))
  filter_upwards [paid,over] with r h₁ h₂
  exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))
end KS.Stability


