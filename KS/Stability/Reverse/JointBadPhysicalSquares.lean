import KS.Stability.Reverse.JointWeakShoulderWeights
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- At bad points the two real flank sampling windows and the raw
receiving four-jet bound still control both spatial gauge slopes. -/
theorem reverse_joint_bad_physical_squares {r₀ r₁ C_U : ℝ} (h₀ : 0≤r₀) (h₁ : r₀<r₁)
    (hp : 0<1-3*r₁^4/20) (up : 0≤C_U) {d : ℝ} (dp : 0<d) :
    ∃ B m₀ : ℝ,0≤B ∧ 1≤m₀ ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) {t : ℝ} (_ht : 0<t)
      (x M c speed : ℝ) (hM : 1≤M),m₀≤M → 0≤c →
      let r := M^(-1/3+d)
      let hr := Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) (-1/3+d)
      let K := M^(1-c)
      let U := physicalKSHeightSlope φ hφ t
      let g := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
      let a := deriv (fun y => -(Real.log (g y))/2)
      (∀ y,r⁻¹*(x-y)∈Icc (1:ℝ) 2 → |U y-speed|≤M) →
      (∀ y,(-r)⁻¹*(x-y)∈Icc (1:ℝ) 2 → |U y-speed|≤M) →
      (∀ i, 1 ≤ i → i ≤ 4 → |iteratedDeriv i U x|≤C_U*M^(1+(i:ℝ)/3)) →
      146*(a x)^4+36*(deriv a x)^2≤B*M^(4/3+4*c) ∧ 72*(a x)^2≤B*M^(2/3+2*c) := by
  obtain ⟨B,J,bp,jp,P⟩ := reverse_joint_weak_shoulder_weights h₀ h₁ hp up
  have jp' := zero_lt_one.trans_le jp
  obtain ⟨m,cut⟩ := eventually_atTop.1 ((tendsto_rpow_neg_atTop dp).eventually_lt_const (by positivity : 0<(1:ℝ)/J))
  refine ⟨B,max 1 m,bp,le_max_left _ _,?_⟩
  intro φ hφ t ht x M c speed hM large hc r hr K U g a left right jets
  have mp := zero_lt_one.trans_le hM
  have kp : 0<K := Real.rpow_pos_of_pos mp _
  have KM : K≤M := by simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hM (by linarith : 1-c≤1))
  let k := M^(1/3+c)
  have kk : 0<k := Real.rpow_pos_of_pos mp _
  have powers (i : ℕ) : k^i=M^((1/3+c)*(i:ℝ)) := by dsimp only [k];rw [Real.rpow_mul_natCast mp.le]
  have wd (i : ℕ) (hi : 1 ≤ i) (h4 : i ≤ 4) : |iteratedDeriv i U x|≤C_U*K*k^i := by
    have e : 1+(i:ℝ)/3≤(1-c)+(1/3+c)*(i:ℝ) := by
      have g : (1:ℝ) ≤ (i:ℝ) := by exact_mod_cast hi
      nlinarith only [mul_le_mul_of_nonneg_left g hc]
    have z := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM e) up
    rw [Real.rpow_add mp (1-c) ((1/3+c)*(i:ℝ)),←powers] at z
    exact (jets i hi h4).trans (by simpa only [mul_assoc] using z)
  have rat : M/K*r⁻¹/k=M^(-d) := by
    dsimp only [K,r,k]
    rw [show M/M^(1-c)=M^c by calc
      _ = M^(1:ℝ)/M^(1-c) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_sub mp];congr 1;ring,←Real.rpow_neg mp.le,←Real.rpow_add mp,←Real.rpow_sub mp]
    congr 1;ring
  have small : J*(M/K*r⁻¹/k)≤1 := by rw [rat,mul_comm];exact ((lt_div_iff₀ jp').mp (cut M ((le_max_right _ _).trans large))).le
  have H := P φ hφ r K M k speed hr kp KM kk ht x left right wd small
  change 146*(a x)^4+36*(deriv a x)^2≤B*k^4 ∧ 72*(a x)^2≤B*k^2 at H
  simpa only [powers,Nat.cast_ofNat,show (1/3+c)*4=4/3+4*c by ring,show (1/3+c)*2=2/3+2*c by ring] using H
end KS.Stability




