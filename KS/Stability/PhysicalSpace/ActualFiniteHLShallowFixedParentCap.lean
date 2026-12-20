import KS.Stability.FiniteIntervals.HLActualShallowChildTube
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
/-- A single uniform terminal contraction at the predetermined d supplies
the physical child cap on the actual protected shallow tube. -/
theorem actual_finite_HL_shallow_child_cap_of_fixed_contraction {κ j C c : ℝ} (hk : 0<κ)
    (hk₁ : κ≤1) (hj : (211/200:ℝ)*κ<j) (C1 : 1≤C) (cp : 0<c) (c1 : c≤1)
    (h4 : let d := min (1/4:ℝ) (c^4); ∃ F η : ℝ,0<η ∧ KSLocalParentContraction C d (c*d^5) F η) :
    ∀ᶠ V : ℝ in atTop,
      let r := V^(-(1/3:ℝ))
      let h := r^4*V^j
      let M := (r^3)⁻¹
      let σ := V^(-κ)
      ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch a b u v x₀ : ℝ),
      a≤b-h → 0<a-4*r^4 → x₀∈Ioo (u+4*h*M) (v-4*h*M) →
      (∀ s∈Icc (a-4*r^4) b,∀ z∈Icc (u-8*r) (v+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch s z|≤M) →
      let H := physicalKSGalileanHeight φ hφ p epoch
      H b x₀-twoFootEnvelopeIn (H b) h u v x₀≤h*M^2*σ →
      ∃ q : ℝ, |q|≤M ∧
        ∀ s∈Icc (b-h*σ/16) b,∀ z,|z-(x₀-q*(b-epoch))|≤h*M*σ/16 →
        |physicalKSGalileanVelocity φ hφ (p+q) epoch s z|≤V^(1-κ/1000) := by
  let d := min (1/4:ℝ) (c^4)
  have dp : 0<d := lt_min (by norm_num) (pow_pos cp _)
  have dsmall : d≤1/4 := min_le_left ..
  have d1 : d<1 := by linarith
  let l := c*d^5
  have lp : 0<l := mul_pos cp (pow_pos dp _)
  have lpaid : l≤d^5 := mul_le_of_le_one_left (pow_nonneg dp.le _) c1
  have lq : l≤1/4 := lpaid.trans ((pow_le_pow_of_le_one dp.le d1.le (show 1≤5 by decide)).trans ((pow_one d).le.trans dsmall))
  have rate := finite_HL_reentry_pick_d cp dp (show d≤c^4 from min_le_right ..)
  change ∃ F η : ℝ,0<η ∧ KSLocalParentContraction C d l F η at h4
  obtain ⟨F,η,ep,parent⟩ := h4
  obtain ⟨E,Ep,raw⟩ := finite_HL_actual_shallow_child_tube hk hk₁ hj C1 dp (by linarith only [dsmall]) lp lpaid lq rate ep parent
  have fee := (tendsto_rpow_atTop (show 0<κ/600-κ/1000 by linarith)).eventually (eventually_ge_atTop E)
  filter_upwards [raw,fee,eventually_ge_atTop (1:ℝ)] with V sale pay hV
  let L := V^(κ/20)
  intro r h M σ φ hφ p epoch a b u v x₀ oldtime past inside cap H shallow
  obtain ⟨q,hq,small⟩ := sale φ hφ p epoch a b u v x₀ oldtime past inside cap shallow
  refine ⟨q,hq,?_⟩
  intro s hs z hz
  have vp := zero_lt_one.trans_le hV
  have rp : 0<r := Real.rpow_pos_of_pos vp _
  have bound := small s hs z hz
  have rcu : r^3=V⁻¹ := by dsimp only [r]; rw [←Real.rpow_natCast (V^(-(1/3:ℝ))) 3,←Real.rpow_mul vp.le]; norm_num [Real.rpow_neg_one]
  have scal : L^(-(1/30:ℝ))=V^(-κ/600) := by dsimp only [L]; rw [←Real.rpow_mul vp.le]; congr 1; ring
  change r^3*|physicalKSGalileanVelocity φ hφ (p+q) epoch s z|≤E*L^(-(1/30:ℝ)) at bound
  rw [rcu,scal] at bound
  have full := mul_le_mul_of_nonneg_left (bound.trans (mul_le_mul_of_nonneg_right pay (Real.rpow_nonneg vp.le _))) vp.le
  rw [←mul_assoc,mul_inv_cancel₀ vp.ne',one_mul,←Real.rpow_add vp] at full
  calc
    _ ≤ V*V^((κ/600-κ/1000)+ -κ/600) := full
    _ = _ := by
      calc
        _ = V^(1:ℝ)*V^((κ/600-κ/1000)+ -κ/600) := by rw [Real.rpow_one]
        _ = _ := by rw [←Real.rpow_add vp]; congr 1; ring
end KS.Stability
