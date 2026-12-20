import KS.Stability.Reverse.JointProtectedMixedCoefficients
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Mixed flux coefficient cost on any model cell, permitting both endpoints across either physical wall. -/
theorem reverse_joint_protected_mixed_integral {α g C₄ C₂ Q : ℝ} (ha : 0<α) (hg : 0<g ∧ g<1)
    (h₄ : 0≤C₄) (h₂ : 0≤C₂) (hQ : 0≤Q) :
    ∃ M₀ : ℝ,1<M₀ ∧ ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ),
      1≤V₀ → M₀≤scaleAmplitude V₀ g n →
      (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+α))) →
      (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) →
      let V := scaleAmplitude V₀ g n
      ∀ {t l r p s₀ : ℝ},0<t → l≤r →
      (∀ i,t∈Icc (j i).a (j i).b) →
      (∀ i y,y∈Icc l r → y+p*(t-s₀)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) →
      (∀ i,1≤(j i).age) →
      (∀ x∈Ioo l r,|deriv (physicalKSHeightSlope φ hφ t) (x+p*(t-s₀))|≤Q*V^(4/3:ℝ)) →
      let A := deriv (fun x => ∑ i,(j i).observe p s₀ x t)
      let Δ := fun x => ∑ i,(j i).θ*(deriv ((j i).bareObservation p s₀ t) x)^2
      ∀ (Y : ℝ → ℝ),Continuous Y → (∀ x,x∉Ioo l r → Y x=0) →
      ∀ (s₁ s₂ : ℝ),s₁≤s₂ →
      C₄*(∫ x in s₁..s₂,(A x^2*Y x)^2)+C₂*(∫ x in s₁..s₂,(deriv A x*Y x)^2)≤
        (∫ x in s₁..s₂,Δ x*(Y x)^2)/16+C₂*(Q+1)^2*V^(4/3-2*α)*(∫ x in s₁..s₂,(Y x)^2) := by
  obtain ⟨M,hm,G⟩ := reverse_joint_protected_mixed_coefficients ha hg h₄ h₂ hQ
  refine ⟨M,hm,?_⟩
  intro V₀ n φ hφ j H hn wt len V t l r p s₀ ht lr htI buf ages jets A Δ Y cy off s₁ s₂ ss
  have P := G V₀ n φ hφ j H hn wt len ht lr htI buf ages jets
  let c := C₂*(Q+1)^2*V^(4/3-2*α)
  let W := fun x => C₄*(A x^2*Y x)^2+C₂*(deriv A x*Y x)^2
  have bnd : ∀ᵐ x ∂volume,W x≤Δ x*(Y x)^2/16+c*(Y x)^2 := by
    filter_upwards [P] with x hx
    by_cases h : x∈Ioo l r
    · have D := mul_le_mul_of_nonneg_right (hx h) (sq_nonneg (Y x))
      change (C₄*(A x)^4+C₂*(deriv A x)^2)*(Y x)^2≤(Δ x/16+c)*(Y x)^2 at D
      dsimp only [W]
      linarith only [D]
    · simp [W,off x h]
  have pre := scaleAmplitude_prefix_ge H hg hn
  have θp (i : Fin (n+1)) : 0≤(j i).θ := by
    rw [wt]; exact Real.rpow_nonneg ((zero_lt_one.trans hm).le.trans (pre i.val (Nat.le_of_lt_succ i.isLt))) _
  have md : Measurable Δ := Finset.measurable_sum _ (fun i _ => measurable_const.mul ((measurable_deriv _).pow_const 2))
  let D₀ := ∑ i,(j i).θ*(2*((j i).L:ℝ))^2
  have dn (x : ℝ) : 0≤Δ x := Finset.sum_nonneg (fun i _ => mul_nonneg (θp i) (sq_nonneg _))
  have db (x : ℝ) : Δ x≤D₀ :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ((j i).bareObservation_deriv_bound p s₀ t x) 2) (θp i))
  have iy := (cy.pow 2).intervalIntegrable (μ:=volume) s₁ s₂
  have id : IntervalIntegrable (fun x => Δ x*(Y x)^2) volume s₁ s₂ := by
    apply (iy.const_mul D₀).mono_fun' ((md.mul (cy.measurable.pow_const 2)).aestronglyMeasurable)
    filter_upwards with x
    change ‖Δ x*(Y x)^2‖≤D₀*(Y x)^2
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (dn x) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (db x) (sq_nonneg _)
  have ir := (id.div_const 16).add (iy.const_mul c)
  have mw : Measurable W :=
    (measurable_const.mul ((((measurable_deriv _).pow_const 2).mul cy.measurable).pow_const 2)).add
      (measurable_const.mul (((measurable_deriv _).mul cy.measurable).pow_const 2))
  have iw : IntervalIntegrable W volume s₁ s₂ := ir.mono_fun' mw.aestronglyMeasurable (by
    filter_upwards [ae_restrict_of_ae (s:=uIoc s₁ s₂) bnd] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg (mul_nonneg h₄ (sq_nonneg _)) (mul_nonneg h₂ (sq_nonneg _)))]
    exact hx)
  have I := intervalIntegral.integral_mono_ae ss iw ir bnd
  rw [intervalIntegral.integral_add (id.div_const 16) (iy.const_mul c),intervalIntegral.integral_div,intervalIntegral.integral_const_mul] at I
  have component (f g : ℝ → ℝ) (mf : Measurable f) (pf : ∀ x,0≤f x) (pg : ∀ x,0≤g x)
      (e : ∀ x,W x=f x+g x) : IntervalIntegrable f volume s₁ s₂ := by
    apply iw.mono_fun' mf.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (pf x),e]
    exact le_add_of_nonneg_right (pg x)
  let Z := fun x => C₄*(A x^2*Y x)^2
  let J := fun x => C₂*(deriv A x*Y x)^2
  have pz (x : ℝ) : 0≤Z x := mul_nonneg h₄ (sq_nonneg _)
  have pj (x : ℝ) : 0≤J x := mul_nonneg h₂ (sq_nonneg _)
  have iz := component Z J (measurable_const.mul ((((measurable_deriv _).pow_const 2).mul cy.measurable).pow_const 2)) pz pj (fun _ => rfl)
  have ij := component J Z (measurable_const.mul (((measurable_deriv _).mul cy.measurable).pow_const 2)) pj pz (fun _ => add_comm _ _)
  change (∫ x in s₁..s₂,Z x+J x)≤_ at I
  rw [intervalIntegral.integral_add iz ij] at I
  dsimp only [Z,J] at I
  simpa only [intervalIntegral.integral_const_mul,c,Pi.pow_apply] using I
end KS.Stability


