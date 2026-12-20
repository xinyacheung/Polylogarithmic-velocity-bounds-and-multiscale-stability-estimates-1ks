import KS.Stability.Clamped.LowerCoefficients
import KS.Stability.Clamped.Resolvent
open Set MeasureTheory
open scoped NNReal ContDiff Topology
namespace KS.Stability
variable {T : ℝ≥0}

noncomputable def greenLower (d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs)) : C(TimeInterval T,CellL2 →L[ℝ] CellL2) := by
  let k := fun t => -(d t)⁻¹^2
  have hk : Continuous k := ((d.continuous.inv₀ (fun t => (hd t).ne')).pow 2).neg
  exact ⟨fun t => k t • cellResolventD2+(cellMultiplication (b t)).comp cellResolventD+
    (cellMultiplication (c t)).comp cellResolvent,
    ((hk.smul continuous_const).add ((cellMultiplication.continuous.comp b.continuous).clm_comp continuous_const)).add
      ((cellMultiplication.continuous.comp c.continuous).clm_comp continuous_const)⟩

theorem green_lower_bound (d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs)) (t : TimeInterval T) (x : CellL2) :
    ‖greenLower d hd b c t x‖ ≤ ((d t)⁻¹^2+‖b t‖+‖c t‖)*‖cellResolventD2 x‖ := by
  let y := cellResolventD2 x
  let z := cellResolventD x
  let w := cellResolvent x
  obtain ⟨h0,h1,_⟩ := resolvent_jets x
  change ‖(-(d t)⁻¹^2) • y+cellProduct (b t) z+cellProduct (c t) w‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  have hb := (cell_product_bound (b t) z).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
  have hc := (cell_product_bound (c t) w).trans (mul_le_mul_of_nonneg_left (h0.trans h1) (norm_nonneg _))
  have hn : ‖(-(d t)⁻¹^2) • y‖=(d t)⁻¹^2*‖y‖ := by rw [norm_smul,norm_neg,Real.norm_of_nonneg (sq_nonneg _)]
  have he := norm_add_le ((-(d t)⁻¹^2) • y) (cellProduct (b t) z)
  rw [hn] at he
  change _ ≤ ((d t)⁻¹^2+‖b t‖+‖c t‖)*‖y‖
  linarith only [he,hb,hc]

theorem green_lower_action (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs)) (v e : ℝ)
    (hc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y = -(v+e*y.val-physicalKSHeightSlope φ hφ (s+t.val) (l t+d t*y.val))/d t ∧
      c t y = deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y.val)-e/(2*d t))
    (q : C(ℝ,ℝ)) (t : TimeInterval T) :
    (((-(d t)⁻¹^4) • cellRestrict q + greenLower d hd b c t (cellRestrict q) : CellL2) : ℝ → ℝ)
      =ᵐ[cellMeasure] pulledAdjoint (l t) (d t) v e (physicalKSHeightSlope φ hφ (s+t.val)) (cellGreen q) := by
  let x := cellRestrict q
  let a := (-(d t)⁻¹^4) • x
  let h := (-(d t)⁻¹^2) • cellResolventD2 x
  let j := cellProduct (b t) (cellResolventD x)
  let k := cellProduct (c t) (cellResolvent x)
  change (↑(a+(h+j+k)) : ℝ → ℝ) =ᵐ[cellMeasure] _
  have J (m : ℕ) (hm : m ≤ 2) : cellResolventJet m hm x =ᵐ[cellMeasure] iteratedDeriv m (cellGreen q) := by
    change cellResolventJet m hm (cellRestrict q) =ᵐ[cellMeasure] _
    rw [resolvent_on_continuous]; exact green_jet_rep m _ q
  have H := (clamped_green_inverse q.continuous).2.2.2.2.2
  filter_upwards [Lp.coeFn_add a (h+j+k),Lp.coeFn_add (h+j) k,Lp.coeFn_add h j,
    Lp.coeFn_smul (-(d t)⁻¹^4) x,Lp.coeFn_smul (-(d t)⁻¹^2) (cellResolventD2 x),
    cell_product_ae (b t) (cellResolventD x),cell_product_ae (c t) (cellResolvent x),
    cell_restrict_ae q,J 0 (by decide),J 1 (by decide),J 2 (by decide),
    ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with y A B C D E F G Q H0 H1 H2 hy
  have hc' := hc t ⟨y,hy.1.le,hy.2⟩
  have clip : clipToInterval y=⟨y,hy.1.le,hy.2⟩ := projIcc_of_mem zero_le_one _
  simp only [A,Pi.add_apply,B,C,a,h,j,k,D,E,F,G,Pi.smul_apply,smul_eq_mul,x,Q,
    cellResolvent,cellResolventD,cellResolventD2,H0,H1,H2,iteratedDeriv_zero,iteratedDeriv_one,
    clip,hc'.1,hc'.2,pulledAdjoint,H]
  ring

end KS.Stability