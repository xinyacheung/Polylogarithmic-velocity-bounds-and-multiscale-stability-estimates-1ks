import KS.Stability.Clamped.ReverseFiniteAncestorAxes

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators Topology
namespace KS.Stability

/-- A real ancestor's protected box. All feet and all physical coefficients
are still those of this ancestor; no current-box substitute occurs. -/
structure ObservedAncestorProtection {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) where
  c : ℝ
  d : ℝ
  K : ℝ
  positiveTime : 0 < j.a
  positiveSlopeCap : 0 < j.L
  nonnegativeK : 0 ≤ K
  inner : Ioo c d ⊆ Ioo (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ))
  feet : ∀ x∈Ioo c d,∀ y,|y-x|≤4*j.age*(j.L:ℝ) →
    y∈Icc (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ))
  slope : ∀ t∈Ioo j.a j.b,∀ y∈Ioo j.u j.v,∀ z∈Ioo j.u j.v,
    |physicalKSGalileanVelocity φ hφ j.speed j.epoch t y-
      physicalKSGalileanVelocity φ hφ j.speed j.epoch t z|≤K*|y-z|
  velocityMeasurable : Measurable (Function.uncurry
    (physicalKSGalileanVelocity φ hφ j.speed j.epoch))
  sourceMeasurable : Measurable (fun z : ℝ × ℝ =>
    physicalKSHeightLinearTerm φ hφ z.1 (z.2+j.speed*(z.1-j.epoch)))

noncomputable def observedAncestorFootSource {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (p s₀ : ℝ) (z : ℝ × ℝ) : ℝ :=
  let f := finiteClippedEnvelopeGap
    (physicalKSGalileanHeight φ hφ j.speed j.epoch) j.hab j.huv j.age
  let y := z.2+p*(z.1-s₀)-j.speed*(z.1-j.epoch)
  let l := y-gapRayLength f (-1) (z.1,y)
  let r := y+gapRayLength f 1 (z.1,y)
  let w := (y-l)/(r-l)
  (1-w)*physicalKSHeightLinearTerm φ hφ z.1 (l+j.speed*(z.1-j.epoch))+
    w*physicalKSHeightLinearTerm φ hφ z.1 (r+j.speed*(z.1-j.epoch))

def ObservedAncestorProtection.domain {φ : H1} {hφ}
    {j : PhysicalFiniteHeightLayer φ hφ} (P : ObservedAncestorProtection j)
    (p s₀ : ℝ) : Set (ℝ × ℝ) :=
  {z | (z.1,z.2+p*(z.1-s₀)-j.speed*(z.1-j.epoch))∈Ioo j.a j.b ×ˢ Ioo P.c P.d}

/-- The source 1063 is consumed directly, including both true finite feet. -/
theorem observed_ancestor_material {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (P : ObservedAncestorProtection j)
    (p s₀ : ℝ) :
    ∀ᵐ z ∂((volume:Measure ℝ).prod volume),z∈P.domain p s₀ →
    deriv (j.observe p s₀ z.2) z.1+
      physicalKSGalileanVelocity φ hφ p s₀ z.1 z.2*
        deriv (fun x => j.observe p s₀ x z.1) z.2=
      j.θ/2*(physicalKSHeightLinearTerm φ hφ z.1 (z.2+p*(z.1-s₀))-
        observedAncestorFootSource j p s₀ z+j.observedGeometry p s₀ z.1 z.2+
        (deriv (j.bareObservation p s₀ z.1) z.2)^2/2) := by
  have H := j.observe_material_ae p s₀ P.c P.d P.K P.positiveTime
    P.positiveSlopeCap P.nonnegativeK P.inner P.feet P.slope
    P.velocityMeasurable P.sourceMeasurable
  filter_upwards [H] with z hz
  intro hD
  have h := hz hD
  simpa only [observedAncestorFootSource,sub_add_cancel] using h

/-- The exact derivative of the same total B has the summed material law.
The product-full set is chosen BEFORE any point or admissible test. -/
theorem finite_ancestor_material {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (P : ∀ i,ObservedAncestorProtection (j i)) (p s₀ : ℝ) :
    ∀ᵐ z ∂((volume:Measure ℝ).prod volume),(∀ i,z∈(P i).domain p s₀) →
    deriv (fun t => ∑ i,(j i).observe p s₀ z.2 t) z.1+
      physicalKSGalileanVelocity φ hφ p s₀ z.1 z.2*
        deriv (fun x => ∑ i,(j i).observe p s₀ x z.1) z.2=
      ∑ i,(j i).θ/2*(physicalKSHeightLinearTerm φ hφ z.1 (z.2+p*(z.1-s₀))-
        observedAncestorFootSource (j i) p s₀ z+(j i).observedGeometry p s₀ z.1 z.2+
        (deriv ((j i).bareObservation p s₀ z.1) z.2)^2/2) := by
  have H := ae_all_iff.2 (fun i => observed_ancestor_material (j i) (P i) p s₀)
  filter_upwards [H,finite_observed_axes_ae j p s₀] with z hz haxes
  intro hd
  rw [haxes.1.deriv,haxes.2.deriv,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => hz i (hd i)

/-- Time reflection is applied to the very same B, not to an arbitrary
extension. The physical receiver velocity is evaluated at terminal-age. -/
theorem finite_ancestor_age_material {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (P : ∀ i,ObservedAncestorProtection (j i)) (p s₀ terminal : ℝ) :
    ∀ᵐ z ∂((volume:Measure ℝ).prod volume),
      (∀ i,(terminal-z.1,z.2)∈(P i).domain p s₀) →
    deriv (fun a => ∑ i,(j i).observe p s₀ z.2 (terminal-a)) z.1-
      physicalKSGalileanVelocity φ hφ p s₀ (terminal-z.1) z.2*
        deriv (fun x => ∑ i,(j i).observe p s₀ x (terminal-z.1)) z.2=
      -(∑ i,(j i).θ/2*(physicalKSHeightLinearTerm φ hφ (terminal-z.1)
        (z.2+p*((terminal-z.1)-s₀))-
        observedAncestorFootSource (j i) p s₀ (terminal-z.1,z.2)+
        (j i).observedGeometry p s₀ (terminal-z.1) z.2+
        (deriv ((j i).bareObservation p s₀ (terminal-z.1)) z.2)^2/2)) := by
  have hr : MeasurePreserving (fun z : ℝ × ℝ => (terminal-z.1,z.2))
      ((volume:Measure ℝ).prod volume) (volume.prod volume) :=
    ((volume:Measure ℝ).measurePreserving_sub_left terminal).prod (MeasurePreserving.id volume)
  have hm := hr.quasiMeasurePreserving.ae (finite_ancestor_material j P p s₀)
  have hx := hr.quasiMeasurePreserving.ae (finite_observed_axes_ae j p s₀)
  filter_upwards [hm,hx] with z hm hx
  intro hD
  have hd := hx.1.comp z.1 ((hasDerivAt_id z.1).const_sub terminal)
  simp only [Function.comp_def,mul_neg,mul_one] at hd
  rw [hd.deriv]
  have hmD := hm hD
  rw [hx.1.deriv] at hmD
  linarith only [hmD]

end KS.Stability
