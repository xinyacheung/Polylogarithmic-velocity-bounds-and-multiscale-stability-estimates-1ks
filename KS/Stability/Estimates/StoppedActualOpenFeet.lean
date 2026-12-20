import KS.Stability.PhysicalSpace.CurrentLayerOrder
import KS.Stability.FiniteIntervals.ActualProtectedFootConsumer
import KS.Stability.PhysicalSpace.ActualFiniteMaterialSum
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators Topology
namespace KS.Stability
/-- Contact layers cancel their physical residual exactly. Only the two
true feet of open layers need radius-K histories. The stopped sequence
pays their sum without dependence on its length. -/
theorem stopped_actual_open_feet {a g : ℝ} (ha : 0<a) (hg : 0<g ∧ g<1) :
    ∃ C m : ℝ,1≤C ∧ 1<m ∧ ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) (p s₀ t x K Y : ℝ),
      let V := scaleAmplitude V₀ g n
      let y := fun i => x+p*(t-s₀)-(j i).speed*(t-(j i).epoch)
      let active := fun i => (j i).bareObservation p s₀ t x≠0
      let e := physicalKSHeightLinearTerm φ hφ t (x+p*(t-s₀))
      1≤V₀ → m≤V → (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+a))) →
      (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) →
      (∀ i,active i → ∃ pl pr,
        ProtectedActualFootPast φ hφ pl t ((j i).finiteLeft t (y i)+(j i).speed*(t-(j i).epoch)) K ∧
        ProtectedActualFootPast φ hφ pr t ((j i).finiteRight t (y i)+(j i).speed*(t-(j i).epoch)) K) →
      (∑ i,(j i).θ/2*((j i).observedFootError p s₀ (t,x)-e))*Y^2 ≤
        (-(∑ i,if (j i).bareObservation p s₀ t x≠0 then (j i).θ else 0)*e/2+
          C*K^2*V^(-2/3-a))*Y^2 := by
  obtain ⟨C,hC,H⟩ := finite_actual_foot_source_bound
  obtain ⟨m,hm,S⟩ := stopped_deep_curvature_budget ha hg
  refine ⟨C,m,hC,hm,?_⟩
  intro V₀ n φ hφ j p s₀ t x K Y V y active e h0 hV hθ hL hfeet
  have mass := (S V₀ n φ hφ j h0 hV hθ hL).1
  have pre := scaleAmplitude_prefix_ge h0 hg hV
  have wt (i : Fin (n+1)) : 0≤(j i).θ := by
    rw [hθ]; exact Real.rpow_nonneg ((zero_lt_one.trans hm).le.trans (pre i.val (Nat.le_of_lt_succ i.isLt))) _
  have each (i : Fin (n+1)) :
      (j i).θ/2*((j i).observedFootError p s₀ (t,x)-e)≤
        (j i).θ*(C*K^2)/2-(if (j i).bareObservation p s₀ t x≠0 then (j i).θ else 0)*e/2 := by
    change (j i).θ/2*((j i).finiteFootSource t (y i)-e)≤_
    by_cases h : active i
    · obtain ⟨pl,pr,hp,hq⟩ := hfeet i h
      rw [ite_eq_left h]
      have b := (le_abs_self _).trans (H φ hφ (j i) t (y i) K pl pr hp hq)
      nlinarith only [mul_le_mul_of_nonneg_left b (wt i)]
    · rw [ite_eq_right h,(j i).finiteFootSource_at_contact t (y i) (not_not.mp h)]
      have pos : y i+(j i).speed*(t-(j i).epoch)=x+p*(t-s₀) := by dsimp [y]; ring
      rw [pos]; dsimp only [e]
      nlinarith only [mul_nonneg (wt i) (mul_nonneg (zero_le_one.trans hC) (sq_nonneg K))]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg Y)
  have pay := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  simp only [Finset.sum_sub_distrib,←Finset.sum_div,←Finset.sum_mul] at pay
  have B := mul_le_mul_of_nonneg_right mass (mul_nonneg (zero_le_one.trans hC) (sq_nonneg K))
  change (∑ i,(j i).θ)*(C*K^2)≤(2*V^(-2/3-a))*(C*K^2) at B
  linarith only [pay,B]
end KS.Stability
