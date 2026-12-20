import KS.Stability.Reverse.JointActualReferenceAllMoments
import KS.Stability.Reverse.JointFlankActualTailWeights
import KS.Stability.Reverse.JointStrongCoreReferencePrice
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- On a genuine matched growing core, all three perturbation squares of the cut
column spend a scale-independent multiple of the reference coercivity norm. -/
theorem reverse_joint_actual_strong_core_price {r₀ r₁ κ B : ℝ} (h₀ : 0≤r₀) (h₁ : r₀<r₁)
    (hPos : 0<1-3*r₁^4/20) (kp : 0<κ) (b₁ : 1≤B) :
    ∃ C : ℝ,0≤C ∧ ∀ {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (r : ℝ) (hr : 0<r) {K : ℝ} (_hK : 0<K)
    {t base width : ℝ} (_ht : 0<t) (_hw : 0<width)
    (_htI : ∀ i,t∈Icc (j i).a (j i).b)
    (_buf : ∀ i x,x∈Icc base (base+width) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)))
    {p dp z : CellL2} (_jet : CellZeroTraceJet p dp z)
    (χ : ℝ → ℝ) (_cχ : ContDiff ℝ 2 χ) (_compact : HasCompactSupport χ)
    (ξ k H δ ε : ℝ),0<k → 1≤H → 0≤δ → δ≤1 → 0≤ε → ε≤1 → H^4*(δ+ε)^2≤1 →

    let l := ξ-H/k
    let u := ξ+H/k
    let U₀ := physicalKSHeightSlope φ hφ t
    let m₀ := physicalTwoFlankCenter φ hφ r hr t
    let a₀ := physicalTwoFlankAmplitude φ hφ r hr K t
    let v := fun y => (U₀ y-m₀ y)/a₀ y
    (∀ x∈Icc l u,|v x|≤2*B) →
    (∀ x ∈ Icc l u, ∀ (i : ℕ), 1 ≤ i → i ≤ 4 → |iteratedDeriv i U₀ x/a₀ x|≤B*k^i) →
    (∀ x ∈ Icc l u, ∀ (i : ℕ), 1 ≤ i → i ≤ 4 → |iteratedDeriv i m₀ x/a₀ x|≤B*ε*k^i) →
    (∀ x ∈ Icc l u, ∀ (i : ℕ), 1 ≤ i → i ≤ 4 → |iteratedDeriv i a₀ x/a₀ x|≤ε*k^i) →
    (∀ x ∈ Icc l u, ∀ (i : ℕ), 1 ≤ i → i ≤ 2 →
      |iteratedDeriv i U₀ x/a₀ x|≤B*k^i*(Real.exp (-(κ*|k*(x-ξ)|))+δ)) →
    let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
    let b := fun x => -(Real.log (w x))/2
    let a := deriv b
    let bg := fun x => (∑ i,(j i).observe 0 0 x t) + b x
    let column := fun x => Real.exp (bg x)*((Real.sqrt width)⁻¹*jetRep z ((x-base)/width))
    let Y := fun x => χ x*column x
    let F := fun x => Real.exp (b x)*Y x
    let S := fun x => (deriv (deriv Y) x+(a x)^2*Y x)^2+(2*a x*deriv Y x+deriv a x*Y x)^2+(deriv (deriv Y) x)^2
    let _U := fun x => 146*(a x)^4+36*(deriv a x)^2
    let _V := fun x => 72*(a x)^2
    let _dist := fun x => |x-ξ|
    let E := ∫ x in l..u,(deriv (deriv F) x)^2
    (∫ x in l..u,S x)≤C*(k^3*(F ξ)^2+k*(deriv F ξ)^2+E) := by
  obtain ⟨C,c₀,P⟩ := reverse_joint_flank_actual_tail_weights h₀ h₁ hPos B 2 b₁ (by norm_num)
  obtain ⟨D,d₀,T⟩ := reverse_joint_strong_core_reference_price kp c₀
  refine ⟨D,d₀,?_⟩
  intro n φ hφ j r hr K hK t base width ht hw htI buf p dp z jet χ cχ compact ξ k H δ ε hk hH dpos dsmall ep esmall small
    l u U₀ m₀ a₀ v shape jets mid amp tail w b a bg column Y F S U V dist E
  have Hk : 0≤H/k := div_nonneg (zero_le_one.trans hH) hk.le
  have hξ : ξ∈Icc l u := ⟨sub_le_self ξ Hk,le_add_of_nonneg_right Hk⟩
  have W := reverse_joint_actual_reference_all_moments j r hr hK h₀ h₁ hPos ht hw htI buf jet l u (hξ.1.trans hξ.2) χ cχ compact ξ hξ
  have cb : ContDiff ℝ 2 b := by
    have cw : ContDiff ℝ 2 w := (physicalTwoFlankWeight_space_contDiff φ hφ r hr hK r₀ r₁ ht).of_le (by decide)
    apply ((cw.log _).neg).div_const
    intro x; have h := physicalTwoFlankWeight_bounds φ hφ r hr K h₀ h₁ hPos t x; exact (h.1.trans_le h.2.1).ne'
  have ca := cb.differentiable_deriv_two.continuous
  have da : Continuous (deriv a) := cb.deriv'.continuous_deriv_one
  have cu : Continuous U := (continuous_const.mul (ca.pow 4)).add (continuous_const.mul (da.pow 2))
  have cv : Continuous V := continuous_const.mul (ca.pow 2)
  have both (x : ℝ) (hx : x∈Icc l u) : U x≤C*k^4*(Real.exp (-(κ*|k*(x-ξ)|))+δ+ε)^2 ∧ V x≤C*k^2*(Real.exp (-(κ*|k*(x-ξ)|))+δ+ε)^2 := by
    let τ := Real.exp (-(κ*|k*(x-ξ)|))+δ
    have tp : 0≤τ := add_nonneg (Real.exp_pos _).le dpos
    have e₁ := Real.exp_le_one_iff.mpr (neg_nonpos_of_nonneg (mul_nonneg kp.le (abs_nonneg (k*(x-ξ)))))
    have t₂ : τ≤2 := by dsimp only [τ]; linarith only [e₁,dsmall]
    exact P φ hφ r hr hK ht x k ε τ hk ep esmall tp t₂ (shape x hx) (jets x hx) (mid x hx) (amp x hx) (tail x hx)
  apply T k H (δ+ε) ξ hk hH (add_nonneg dpos ep) small U V cu cv
  · intro x hx
    simpa only [add_assoc] using (both x hx).1
  · intro x hx
    simpa only [add_assoc] using (both x hx).2
  · exact intervalIntegral.integral_nonneg (hξ.1.trans hξ.2) (fun y _ => sq_nonneg _)
  · exact W
end KS.Stability
