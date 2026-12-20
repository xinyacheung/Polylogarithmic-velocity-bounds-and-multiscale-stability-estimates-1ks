import KS.Stability.Estimates.StoppedDeepCurvatureBudget
open Filter Set MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- On the full genuine prefix, both the cap times total weight and the cubed material moment
can be made arbitrarily small. The core frequency bound may be applied afterwards. -/
theorem reverse_joint_stopped_core_price {a g C ρ : ℝ} (ha : 0<a) (hg : 0<g ∧ g<1)
    (hC : 0≤C) (hρ : 0<ρ) :
    ∃ m : ℝ,1<m ∧ ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ),
      1≤V₀ → m≤scaleAmplitude V₀ g n →
      (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+a))) →
      (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) →
      let V := scaleAmplitude V₀ g n
      let Θ := ∑ i,(j i).θ
      let Λ := ∑ i,(j i).θ*((j i).L:ℝ)^(2/3:ℝ)
      ∀ cap : ℝ,cap≤C*V^(2/3:ℝ) → cap*Θ≤ρ ∧ Λ^3≤ρ := by
  let L := min 1 (ρ/(2*(C+4)))
  have Lp : 0<L := lt_min zero_lt_one (div_pos hρ (by positivity))
  have ev := ((tendsto_rpow_neg_atTop (mul_pos ha hg.1)).eventually_lt_const
    (by norm_num : (0:ℝ)<1/2)).and
    ((tendsto_rpow_neg_atTop (mul_pos (by linarith : 0<2/3+a) hg.1)).eventually_lt_const
      (by norm_num : (0:ℝ)<1/2))
  obtain ⟨l,H⟩ := eventually_atTop.1 (ev.and ((tendsto_rpow_neg_atTop ha).eventually_lt_const Lp))
  let m := max 2 l
  have hm : 1<m := lt_of_lt_of_le (by norm_num : (1:ℝ)<2) (le_max_left _ _)
  have hl : l≤m := le_max_right _ _
  refine ⟨m,hm,?_⟩
  intro V₀ n φ hφ j H₀ hn wt len V Θ Λ cap hc
  have hv : 0<V := (zero_lt_one.trans hm).trans_le hn
  have vi := scaleAmplitude_prefix_ge H₀ hg hn
  obtain ⟨bΛ,bΘ⟩ := scaleAmplitude_material_sums V₀ g m a H₀ hg hm ha n hn
    (by simpa only [neg_mul] using (H m hl).1.1.le)
    (by simpa only [neg_mul] using (H m hl).1.2.le)
  rw [←Fin.sum_univ_eq_sum_range] at bΛ bΘ
  have hp (i : Fin (n+1)) : 0≤(j i).θ := by
    rw [wt]; exact Real.rpow_nonneg ((zero_lt_one.trans hm).le.trans (vi i.val (Nat.le_of_lt_succ i.isLt))) _
  have small : V^(-a)≤L := (H V (hl.trans hn)).2.le
  have L₁ : L≤1 := min_le_left _ _
  have L₂ : L*(2*(C+4))≤ρ := (le_div_iff₀ (by positivity : 0<2*(C+4))).mp (min_le_right _ _)
  constructor
  · have T : Θ≤2*V^(-(2/3+a)) := by simpa only [Θ,wt] using bΘ
    calc
      _ ≤ (C*V^(2/3:ℝ))*(2*V^(-(2/3+a))) := mul_le_mul hc T (Finset.sum_nonneg (fun i _ => hp i)) (mul_nonneg hC (Real.rpow_nonneg hv.le _))
      _ = 2*C*V^(-a) := by
        rw [show (C*V^(2/3:ℝ))*(2*V^(-(2/3+a)))=(2*C)*(V^(2/3:ℝ)*V^(-(2/3+a))) by ring,←Real.rpow_add hv]
        congr 2; ring
      _ ≤ 2*C*L := mul_le_mul_of_nonneg_left small (by positivity)
      _ ≤ ρ := by linarith only [L₂,Lp]
  · have b : Λ≤2*L := calc
        _ ≤ ∑ i : Fin (n+1),(j i).θ*(scaleAmplitude V₀ g i.val)^(2/3:ℝ) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (j i).L.property (len i) (by norm_num)) (hp i))
        _ ≤ _ := by simp only [wt]; linarith only [bΛ,small]
    have Λp : 0≤Λ := Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (Real.rpow_nonneg (j i).L.property _))
    have Ls : L^2≤1 := by simpa using pow_le_pow_left₀ Lp.le L₁ 2
    nlinarith only [pow_le_pow_left₀ Λp b 3,mul_le_mul_of_nonneg_right Ls Lp.le,L₂,mul_nonneg hC Lp.le]
end KS.Stability
