import KS.Stability.Estimates.StoppedActualOpenFeet
import KS.Stability.PhysicalSpace.ActualFiniteSignedPressure
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators Topology
namespace KS.Stability
/-- Price the physical signed coefficient from the actual receiving-rectangle
identity. Neither its geometry nor its slope-square dissipation is used to
pay for the chord endpoints. -/
theorem stopped_actual_signed_pressure {a g : ℝ} (ha : 0<a) (hg : 0<g ∧ g<1) :
    ∃ C m : ℝ,1≤C ∧ 1<m ∧ ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) (p s₀ t x K Y : ℝ),
      let V := scaleAmplitude V₀ g n
      let y := fun i => x+p*(t-s₀)-(j i).speed*(t-(j i).epoch)
      let active := fun i => (j i).bareObservation p s₀ t x≠0
      let Θ := ∑ i,if (j i).bareObservation p s₀ t x≠0 then (j i).θ else 0
      let G := ∑ i,(j i).θ/2*((j i).observedGeometry p s₀ t x)
      let D := ∑ i,(j i).θ*(deriv ((j i).bareObservation p s₀ t) x)^2
      let X := x+p*(t-s₀)
      1≤V₀ → m≤V → (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+a))) →
      (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) →
      (∀ i,active i → ∃ pl pr,
        ProtectedActualFootPast φ hφ pl t ((j i).finiteLeft t (y i)+(j i).speed*(t-(j i).epoch)) K ∧
        ProtectedActualFootPast φ hφ pr t ((j i).finiteRight t (y i)+(j i).speed*(t-(j i).epoch)) K) →
      physicalFiniteSignedWeakPressure j p s₀ (t,x)*Y^2 ≤
        (deriv (physicalKSHeightSlope φ hφ t) X/2-Θ*physicalKSHeightLinearTerm φ hφ t X/2+
          C*K^2*V^(-2/3-a)-G-D/4)*Y^2 := by
  obtain ⟨C,m,hC,hm,F⟩ := stopped_actual_open_feet ha hg
  refine ⟨C,m,hC,hm,?_⟩
  intro V₀ n φ hφ j p s₀ t x K Y V y active Θ G D X h0 hV hθ hL feet
  let e := physicalKSHeightLinearTerm φ hφ t X
  let q := deriv (physicalKSHeightSlope φ hφ t) X
  let B := ∑ i,(j i).θ/2*((j i).observedFootError p s₀ (t,x)-e)
  have pay := F V₀ n φ hφ j p s₀ t x K 1 h0 hV hθ hL feet
  change B*1^2≤(-Θ*e/2+C*K^2*V^(-2/3-a))*1^2 at pay
  simp only [one_pow,mul_one] at pay
  have identity : physicalFiniteSignedWeakPressure j p s₀ (t,x)=q/2+B-G-D/4 := by
    unfold physicalFiniteSignedWeakPressure
    let d := fun i => (deriv ((j i).bareObservation p s₀ t) x)^2
    let geom := fun i => (j i).observedGeometry p s₀ t x
    let f := fun i => (j i).observedFootError p s₀ (t,x)
    change q/2-(∑ i,(j i).θ/2*(e-f i+geom i+d i/2))=_
    have each (i) : (j i).θ/2*(e-f i+geom i+d i/2)=
        -((j i).θ/2*(f i-e))+(j i).θ/2*geom i+((j i).θ*d i)/4 := by ring
    simp only [each,Finset.sum_add_distrib,Finset.sum_neg_distrib,←Finset.sum_div]
    dsimp only [B,G,D,f,geom,d]; ring
  rw [identity]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg Y)
  change q/2+B-G-D/4≤q/2-Θ*e/2+C*K^2*V^(-2/3-a)-G-D/4
  linarith only [pay]
end KS.Stability