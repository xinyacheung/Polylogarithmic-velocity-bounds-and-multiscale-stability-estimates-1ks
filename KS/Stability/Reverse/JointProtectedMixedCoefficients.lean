import KS.Stability.Reverse.JointStoppedCorePrice
import KS.Stability.JointWalls.ProtectedCurvature
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- After flux integration, arbitrary prescribed quartic and curvature coefficients
cost one sixteenth of the material reserve and a lower power of the stopped amplitude. -/
theorem reverse_joint_protected_mixed_coefficients {α g C₄ C₂ Q : ℝ} (ha : 0<α) (hg : 0<g ∧ g<1)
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
      ∀ᵐ x ∂volume,x∈Ioo l r → C₄*(A x)^4+C₂*(deriv A x)^2≤Δ x/16+C₂*(Q+1)^2*V^(4/3-2*α) := by
  let ρ := 1/(4*(C₄+1))
  have hp : 0<ρ := by dsimp [ρ]; positivity
  obtain ⟨m,hm,B⟩ := reverse_joint_stopped_core_price ha hg (C:=0) le_rfl hp
  obtain ⟨k,hk,D⟩ := stopped_deep_curvature_budget ha hg
  refine ⟨max m k,hm.trans_le (le_max_left _ _),?_⟩
  intro V₀ n φ hφ j H hn wt len V t l r p s₀ ht lr htI buf ages jets A Δ
  have hn₁ := (le_max_left m k).trans hn
  have hn₂ := (le_max_right m k).trans hn
  have pre := scaleAmplitude_prefix_ge H hg hn₁
  have hj (i : Fin (n+1)) : 0≤(j i).θ := by
    rw [wt]; exact Real.rpow_nonneg ((zero_lt_one.trans hm).le.trans (pre i.val (Nat.le_of_lt_succ i.isLt))) _
  have small := (B V₀ n φ hφ j H hn₁ wt len 0 (by simp)).2
  have Θ := (D V₀ n φ hφ j H hn₂ wt len).1
  have curv := joint_wall_protected_curvature φ hφ j α V Q t p s₀ l r hQ (hm.le.trans hn₁) lr ht htI buf hj ages Θ jets
  filter_upwards [curv] with x hx
  intro mem
  let v := fun i : Fin (n+1) => deriv ((j i).bareObservation p s₀ t) x
  have mat := (layeredMaterial_bounds (C:=2) Finset.univ (fun i => (j i).θ) v (fun i => ((j i).L:ℝ))
    (fun i _ => hj i) (fun i _ => (j i).L.coe_nonneg) (fun i _ => (j i).bareObservation_deriv_bound p s₀ t x)).1
  have equ : A x=(∑ i,(j i).θ*v i)/2 :=
    physicalFiniteObservedLayers_material_slope j p s₀ t l r x ht htI buf (mem_Icc_of_Ioo mem)
  rw [←equ] at mat
  let Λ := ∑ i,(j i).θ*((j i).L:ℝ)^(2/3:ℝ)
  change Λ^3≤ρ at small
  change (A x)^4≤2^2*Λ^3*Δ x/16 at mat
  have dp : 0≤Δ x := Finset.sum_nonneg (fun i _ => mul_nonneg (hj i) (sq_nonneg _))
  have P : ρ*(4*(C₄+1))=1 := by dsimp only [ρ]; field_simp
  have b : 4*C₄*Λ^3≤1 := by nlinarith only [mul_le_mul_of_nonneg_left small h₄,P,hp]
  have q := hx mem
  change 34*(deriv A x)^2 ≤ 34*(Q+1)^2*V^(4/3-2*α) at q
  nlinarith only [mul_le_mul_of_nonneg_left mat h₄,mul_le_mul_of_nonneg_right b dp,mul_le_mul_of_nonneg_left q h₂]
end KS.Stability
