import KS.Stability.Estimates.StoppedObservedMaterialPayment
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators
namespace KS.Stability
/-- Cover all mixed fourth powers introduced by a physical linear tilt,
while keeping half of the material reserve for the rest of the estimate. -/
theorem joint_wall_tilted_material_reserve {a g : ℝ} (ha : 0<a) (hg : 0<g ∧ g<1) :
    ∃ m : ℝ,1<m ∧ ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) (t l w x β : ℝ),
      1≤V₀ → m≤scaleAmplitude V₀ g n →
      (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+a))) →
      (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) →
      0<t → (∀ i,t∈Icc (j i).a (j i).b) →
      (∀ i y,y∈Icc l (l+w) → y+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) →
      x∈Icc l (l+w) →
      let A := deriv (fun ξ => ∑ i,(j i).observe 0 0 ξ t) x
      let Δ := ∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
      513*(A+β)^4≤513*A^4+Δ/16+4104*β^4 ∧ 513*(A+β)^4≤Δ/8+4104*β^4 := by
  obtain ⟨m,hm,P⟩ := stopped_observed_material_payment 7182 0 a g (by norm_num) (by norm_num) ha hg
  refine ⟨m,hm,?_⟩
  intro V₀ n φ hφ j t l w x β h0 hv θ amp ht times buf hx A Δ
  let J (i : ℕ) := if hi : i<n+1 then j ⟨i,hi⟩ else j 0
  have H := P V₀ n φ hφ J 0 0 t l (l+w) x 0 1 h0 hv le_rfl (Real.rpow_nonneg
    ((zero_lt_one.trans hm).le.trans hv) _) (fun i hi => by simpa only [J,dite_eq_left (Nat.lt_succ_of_le hi)] using θ ⟨i,Nat.lt_succ_of_le hi⟩)
    (fun i hi => by simpa only [J,dite_eq_left (Nat.lt_succ_of_le hi)] using amp ⟨i,Nat.lt_succ_of_le hi⟩) ht
    (fun i hi => by simpa only [J,dite_eq_left (Nat.lt_succ_of_le hi)] using times ⟨i,Nat.lt_succ_of_le hi⟩)
    (fun i hi => by simpa only [J,dite_eq_left (Nat.lt_succ_of_le hi)] using buf ⟨i,Nat.lt_succ_of_le hi⟩) hx
  simp only [J,Fin.isLt,dite_eq_left,Fin.eta,one_pow,zero_mul,add_zero,mul_one] at H
  have mat : 7182*A^4≤Δ/8 := by dsimp only [A,Δ]; linarith only [H]
  have quart : (A+β)^4≤8*(A^4+β^4) := by
    have H₁ : (A+β)^2≤2*(A^2+β^2) := by nlinarith only [sq_nonneg (A-β)]
    have H₂ := pow_le_pow_left₀ (sq_nonneg _) H₁ 2
    nlinarith only [H₂,sq_nonneg (A^2-β^2)]
  constructor <;> linarith only [mat,quart,show 0≤A^4 by positivity]
end KS.Stability
