import KS.Stability.Reverse.JointPureReferenceDefect
import KS.Stability.Reverse.JointFlankFieldCellBudget
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Under the actual two-flank and receiving-jet caps, the signed
parameter residual has a single curvature debit and the lower physical
power of M times the actual joint-gauge mass. All constants precede
the choice of background, physical time, cutoff and cell. -/
theorem reverse_joint_galilean_pure_uniform_budget {r₀ r₁ C_U : ℝ}
    (h₀ : 0≤r₀) (h₁ : r₀<r₁) (hPos : 0<1-3*r₁^4/20) (hU₀ : 0≤C_U)
    (d η : ℝ) (hd : 0<d) (hη : 0<η) :
    ∃ m₀ B : ℝ,1≤m₀ ∧ 0≤B ∧
      ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (M c : ℝ) (hM : 1≤M),m₀≤M → 0≤c →
      ∀ {t : ℝ},0<t → ∀ (l u speed : ℝ),l≤u →
      let r := M^(-1/3+d)
      let hr := Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) (-1/3+d)
      let K := M^(1-c)
      let C := physicalFlankReferenceCoefficients φ hφ r hr K r₀ r₁ t
      let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
      (∀ x∈Icc l u,|C.velocity x-speed|≤M) →
      (∀ x∈Icc l u,∀ y,r⁻¹*(x-y)∈Icc (1:ℝ) 2 → |C.velocity y-speed|≤M) →
      (∀ x∈Icc l u,∀ y,(-r)⁻¹*(x-y)∈Icc (1:ℝ) 2 → |C.velocity y-speed|≤M) →
      (∀ x∈Icc l u,∀ n,1≤n → n≤4 → |iteratedDeriv n C.velocity x|≤C_U*M^(1+(n:ℝ)/3)) →
      ∀ (Y : ℝ → ℝ),ContDiff ℝ 1 Y → AbsolutelyContinuousOnInterval (deriv Y) l u →
      (∀ᵐ x ∂volume,DifferentiableAt ℝ (deriv Y) x) → MemLp (deriv (deriv Y)) 2 volume →
      Y l=0 → Y u=0 →
      let F := fun x => Real.exp (-(Real.log (w x))/2)*Y x
      (∫ x in l..u,2*C.spatialError x*(deriv F x)^2-C.pressureError x*(F x)^2/2)≤
        η*(∫ x in l..u,(deriv (deriv F) x)^2)+B*M^(4/3+4*c-d)*(∫ x in l..u,(Y x)^2) := by
  let L := min (1-3*r₁^4/20) (17/20)
  have Lp : 0<L := lt_min hPos (by norm_num)
  obtain ⟨m₀,B,m₀p,Bp,budget⟩ := reverse_joint_flank_field_cell_budget h₀ h₁ hU₀ d η hd hη
  refine ⟨m₀,B/L,m₀p,div_nonneg Bp Lp.le,?_⟩
  intro φ hφ M c hM large hc t ht l u speed lu r hr K C w center left right jets Y cy ac dz q₂ yl yu F
  have Kp : 0<K := Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) _
  have bound (x : ℝ) : L≤w x := (physicalTwoFlankWeight_bounds φ hφ r hr K h₀ h₁ hPos t x).2.1
  let b := fun x => -(Real.log (w x))/2
  have pos (x : ℝ) := Lp.trans_le (bound x)
  have cw : ContDiff ℝ 2 w := (physicalTwoFlankWeight_space_contDiff φ hφ r hr Kp r₀ r₁ ht).of_le (by decide)
  have cb : ContDiff ℝ 2 b := ((cw.log (fun x => (pos x).ne')).neg).div_const 2
  obtain ⟨cf,af,ad,id,iq,v₀,_⟩ := reverse_joint_pure_test_regularity b Y l u lu cb cy ac dz q₂
  have mix := id.continuousOn_mul (cf.continuous.continuousOn (s:=uIcc l u))
  have U := (budget φ hφ M c hM large hc ht l u speed lu center left right jets F (cf.differentiable (by decide))
    af ad (v₀ l yl) (v₀ u yu) iq mix).2
  have pt (x : ℝ) : (F x)^2≤L⁻¹*(Y x)^2 := by
    have Q : (Real.exp (-(Real.log (w x))/2))^2=(w x)⁻¹ := by
      rw [sq,←Real.exp_add,show -(Real.log (w x))/2+ -(Real.log (w x))/2= -(Real.log (w x)) by ring,
        Real.exp_neg,Real.exp_log (pos x)]
    change (Real.exp (-(Real.log (w x))/2)*Y x)^2≤_
    rw [mul_pow,Q]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ Lp (bound x)) (sq_nonneg _)
  have mass := intervalIntegral.integral_mono_on (μ:=volume) lu ((cf.continuous.pow 2).intervalIntegrable l u)
    (((cy.continuous.pow 2).intervalIntegrable l u).const_mul L⁻¹) (fun x _ => pt x)
  rw [intervalIntegral.integral_const_mul] at mass
  change (∫ x in l..u,(F x)^2)≤L⁻¹*(∫ x in l..u,(Y x)^2) at mass
  have V := mul_le_mul_of_nonneg_left mass (mul_nonneg Bp (Real.rpow_nonneg (zero_le_one.trans hM) (4/3+4*c-d : ℝ)))
  apply U.trans
  change _≤η*(∫ x in l..u,(deriv (deriv F) x)^2)+(B/L)*M^(4/3+4*c-d)*(∫ x in l..u,(Y x)^2)
  apply add_le_add le_rfl
  exact V.trans_eq (by rw [div_eq_mul_inv B L]; ring)

end KS.Stability



