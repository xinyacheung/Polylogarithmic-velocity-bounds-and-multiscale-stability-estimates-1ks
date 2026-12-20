import KS.Stability.Reverse.JointCorePhysicalPrice
import KS.Stability.Reverse.JointStoppedCorePrice
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- All stopped material cap debits of the joint core comparison leave an eighth of
the true material dissipation in reserve. The single threshold precedes every trajectory. -/
theorem reverse_joint_core_uniform_reserve {α g C ε : ℝ} (ha : 0<α) (hg : 0<g ∧ g<1)
    (hC : 0≤C) (hε : 0<ε) :
    ∃ M₀ : ℝ,1<M₀ ∧ ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ),
      1≤V₀ → M₀≤scaleAmplitude V₀ g n →
      (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+α))) →
      (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) →
    ∀ {t l w : ℝ},0<t → 0<w →
    (∀ i,t∈Icc (j i).a (j i).b) →
    (∀ i y,y∈Icc l (l+w) → y+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) →
    ∀ (b₀ m : ℝ → ℝ) (Y : ℝ → ℝ) (_cb : ContDiff ℝ 2 b₀),
    let a := deriv b₀
    let A := deriv (fun x => ∑ i,(j i).observe 0 0 x t)
    let S := fun x => A x+a x
    let Δ := fun x => ∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
    let G := fun x => ∑ i,(j i).θ/2*((j i).observedGeometry 0 0 t x)
    let feet := fun x => ∑ i,(j i).θ*(j i).observedFootError 0 0 (t,x)
    let Θ := ∑ i,(j i).θ
    let _Λ := ∑ i,(j i).θ*((j i).L:ℝ)^(2/3:ℝ)
    let q := fun x => deriv (physicalKSHeightSlope φ hφ t) x
    let e := physicalKSHeightLinearTerm φ hφ t
    ∀ᵐ x ∂volume,x∈Ioo l (l+w) → (a x)^2≤C*(scaleAmplitude V₀ g n)^(2/3:ℝ) →
      let f := Y x
      let g := deriv Y x
      let z := deriv (deriv Y) x
      jointSpatialDensity (S x) (deriv S x) (2*(physicalFiniteSignedWeakPressure j 0 0 (t,x)+m x)) f g z≤
        jointSpatialDensity (a x) (deriv a x) (q x+2*m x) f g z+
        ε*((z+(a x)^2*f)^2+(2*a x*g+deriv a x*f)^2)+
        (1+ε⁻¹)*(8*(A x)^2*g^2+2*(deriv A x)^2*f^2)+
        (-Δ x/8+1-
          Θ*e x/2+feet x/2-G x)*f^2 := by
  let D := 1+ε⁻¹
  have Dp : 0<D := by dsimp only [D]; positivity
  let ρ := min (1/4) ((1/64)/D)
  have hp : 0<ρ := lt_min (by norm_num) (div_pos (by norm_num) Dp)
  obtain ⟨M₀,H₀,B⟩ := reverse_joint_stopped_core_price ha hg hC hp
  refine ⟨M₀,H₀,?_⟩
  intro V₀ n φ hφ j H hn wt len t l w ht hw htI buf b₀ m Y cb a A S Δ G feet Θ Λ q e
  have pre := scaleAmplitude_prefix_ge H hg hn
  have hj (i : Fin (n+1)) : 0≤(j i).θ := by
    rw [wt]; exact Real.rpow_nonneg ((zero_lt_one.trans H₀).le.trans (pre i.val (Nat.le_of_lt_succ i.isLt))) _
  have P := reverse_joint_core_physical_price j ht hw htI hj buf b₀ m Y cb ε (1/16) hε (by norm_num)
  filter_upwards [P] with x hx
  intro mem cap f g' z
  have Px := hx mem ((a x)^2) le_rfl
  have Bx := B V₀ n φ hφ j H hn wt len ((a x)^2) cap
  change (a x)^2*Θ≤ρ ∧ Λ^3≤ρ at Bx
  have Dρ : ρ*D≤1/64 := (le_div_iff₀ Dp).mp (min_le_right _ _)
  have Rρ : ρ≤1/4 := min_le_left _ _
  have cap₁ : D*(2*(a x)^2*Θ+Λ^3/2)+1/16-1/4≤ -(1/8) := by
    nlinarith only [mul_le_mul_of_nonneg_left Bx.1 Dp.le,mul_le_mul_of_nonneg_left Bx.2 Dp.le,Dρ]
  have dp : 0≤Δ x := Finset.sum_nonneg (fun i _ => mul_nonneg (hj i) (sq_nonneg _))
  have cap₂ : Θ*(a x)^2/(4*(1/16)) ≤ 1 := by
    rw [mul_comm Θ]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<4*(1/16))).2
    norm_num
    exact Bx.1.trans Rρ
  apply Px.trans
  change _+(_-Θ*e x/2+feet x/2-G x)*f^2 ≤ _+(_-Θ*e x/2+feet x/2-G x)*f^2
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg f)
  dsimp only [D] at cap₁
  linarith only [mul_le_mul_of_nonneg_right cap₁ dp,cap₂]
end KS.Stability
