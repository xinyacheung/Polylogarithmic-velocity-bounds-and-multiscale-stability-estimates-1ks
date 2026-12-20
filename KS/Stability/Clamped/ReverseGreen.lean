import KS.Stability.Clamped.ReverseEnergy
import KS.Stability.Clamped.GreenGenerator
import KS.Stability.Estimates.CommonCurvaturePath
import KS.Stability.Estimates.DenseGreenTrace
import KS.Stability.Clamped.GreenEnergyTimeLaw
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}

/-- Direction-free curvature data, without claiming that the reverse path
solves the forward physical PDE. -/
def ReverseClampedEvolution.toCurvaturePath
    {φ : H1} {hφ : star (h1ToL2 φ) = h1ToL2 φ} {s : ℝ}
    {l d : C(TimeInterval T, ℝ)} {v e M : ℝ} {g : CellL2}
    (W : ReverseClampedEvolution φ hφ s l d v e M g) : CurvaturePath T :=
  ⟨W.agePath, W.ageCurvature, W.weakContinuous, W.curvatureIdentity⟩

theorem reverse_lower_coefficients
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (hs : 0 < s) (l d : C(TimeInterval T, ℝ)) (hd : ∀ t, 0 < d t) (v e : ℝ) :
    ∃ b c : C(TimeInterval T, CellCoeffs), ∀ t : TimeInterval T, ∀ y : Icc (0:ℝ) 1,
      b t y = (v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      c t y = e/(2*d (timeReverse T t)) := by
  let I := Icc (0:ℝ) 1
  have hy : Continuous (fun p : TimeInterval T × I => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hu := (pulledPhysicalSlope φ hφ s hs l d).continuous.comp
    (continuous_fst.prodMk hy)
  have hi : Continuous (fun p : TimeInterval T × I => (d p.1)⁻¹) :=
    (d.continuous.comp continuous_fst).inv₀ (fun p => (hd p.1).ne')
  let B : C(TimeInterval T × I, ℝ) :=
    ⟨_, (((continuous_const (y := v)).add ((continuous_const (y := e)).mul hy)).sub hu).mul hi⟩
  let C : C(TimeInterval T × I, ℝ) :=
    ⟨_, (continuous_const (y := e)).mul (hi.mul (continuous_const (y := (2:ℝ)⁻¹)))⟩
  refine ⟨B.curry.comp (timeReverse T), C.curry.comp (timeReverse T), fun t y => ⟨?_, ?_⟩⟩
  · rfl
  · change e * ((d (timeReverse T t))⁻¹ * 2⁻¹) = _
    simp only [div_eq_mul_inv, mul_inv_rev]

theorem reverse_green_action
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (l d : C(TimeInterval T, ℝ)) (hd : ∀ t, 0 < d t)
    (b c : C(TimeInterval T, CellCoeffs)) (v e : ℝ)
    (hc : ∀ t : TimeInterval T, ∀ y : Icc (0:ℝ) 1,
      b t y = (v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      c t y = e/(2*d (timeReverse T t)))
    (q : C(ℝ, ℝ)) (t : TimeInterval T) :
    (greenGenerator (d.comp (timeReverse T)) (fun t => hd (timeReverse T t))
      b c t (cellRestrict q) : ℝ → ℝ) =ᵐ[cellMeasure]
      pulledPrimal (l (timeReverse T t)) (d (timeReverse T t)) v e
        (physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)) (cellGreen q) := by
  let δ := d (timeReverse T t)
  let x := cellRestrict q
  let a := (-δ⁻¹^4) • x
  let h := (-δ⁻¹^2) • cellResolventD2 x
  let j := cellProduct (b t) (cellResolventD x)
  let k := cellProduct (c t) (cellResolvent x)
  change (↑(a+(h+j+k)) : ℝ → ℝ) =ᵐ[cellMeasure] _
  have J (m : ℕ) (hm : m ≤ 2) :
      cellResolventJet m hm x =ᵐ[cellMeasure] iteratedDeriv m (cellGreen q) := by
    change cellResolventJet m hm (cellRestrict q) =ᵐ[cellMeasure] _
    rw [resolvent_on_continuous]
    exact green_jet_rep m _ q
  have H := (clamped_green_inverse q.continuous).2.2.2.2.2
  filter_upwards [Lp.coeFn_add a (h+j+k), Lp.coeFn_add (h+j) k, Lp.coeFn_add h j,
    Lp.coeFn_smul (-δ⁻¹^4) x, Lp.coeFn_smul (-δ⁻¹^2) (cellResolventD2 x),
    cell_product_ae (b t) (cellResolventD x),
    cell_product_ae (c t) (cellResolvent x), cell_restrict_ae q,
    J 0 (by decide), J 1 (by decide), J 2 (by decide),
    ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))]
    with y A B C D E F G Q H0 H1 H2 hy
  have hc' := hc t ⟨y, hy.1.le, hy.2⟩
  have clip : clipToInterval y = ⟨y, hy.1.le, hy.2⟩ := projIcc_of_mem zero_le_one _
  simp only [A, Pi.add_apply, B, C, a, h, j, k, D, E, F, G, Pi.smul_apply, smul_eq_mul,
    x, Q, cellResolvent, cellResolventD, cellResolventD2, H0, H1, H2,
    iteratedDeriv_zero, iteratedDeriv_one, clip, hc'.1, hc'.2, pulledPrimal, H, δ]
  ring

theorem reverse_green_weak_data
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (l d : C(TimeInterval T, ℝ)) (hd : ∀ t, 0 < d t)
    (v e M : ℝ) (g : CellL2) (W : ReverseClampedEvolution φ hφ s l d v e M g)
    (b c : C(TimeInterval T, CellCoeffs))
    (hc : ∀ t : TimeInterval T, ∀ y : Icc (0:ℝ) 1,
      b t y = (v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      c t y = e/(2*d (timeReverse T t)))
    (q : C(ℝ, ℝ)) (t : TimeInterval T) :
    inner ℝ (cellResolvent (W.agePath t)-cellResolvent g) (cellRestrict q) =
      ∫ r in (0:ℝ)..t.val, inner ℝ (W.agePath (projIcc 0 T.val T.property r))
        (greenGenerator (d.comp (timeReverse T)) (fun t => hd (timeReverse T t))
          b c (projIcc 0 T.val T.property r) (cellRestrict q)) := by
  let x := cellRestrict q
  let f := cellGreen q
  obtain ⟨hf, h0, h1, d0, d1, _⟩ := clamped_green_inverse q.continuous
  have rep : ClampedRep (cellResolvent x) f := by
    refine ⟨hf.of_le (by decide), h0, h1, d0, d1, ?_⟩
    change f =ᵐ[cellMeasure] cellResolventJet 0 (by decide) (cellRestrict q)
    rw [resolvent_on_continuous]
    simpa only [iteratedDeriv_zero] using (green_jet_rep 0 (by decide) q).symm
  obtain ⟨G, hG, H⟩ := W.equation _ f rep hf
  have eqn (t : TimeInterval T) : G t =
      greenGenerator (d.comp (timeReverse T)) (fun t => hd (timeReverse T t)) b c t x :=
    Lp.ext ((hG t).trans (reverse_green_action φ hφ s l d hd b c v e hc q t).symm)
  rw [inner_sub_left, resolvent_symmetric, resolvent_symmetric]
  refine (H t).trans (intervalIntegral.integral_congr (fun r _ => ?_))
  exact congrArg (inner ℝ _) (eqn _)

theorem reverse_green_trace
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (l d : C(TimeInterval T, ℝ)) (hd : ∀ t, 0 < d t)
    (v e M : ℝ) (g : CellL2) (W : ReverseClampedEvolution φ hφ s l d v e M g)
    (b c : C(TimeInterval T, CellCoeffs))
    (hc : ∀ t : TimeInterval T, ∀ y : Icc (0:ℝ) 1,
      b t y = (v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      c t y = e/(2*d (timeReverse T t))) :
    GreenTrace
      (greenGenerator (d.comp (timeReverse T)) (fun t => hd (timeReverse T t)) b c)
      W.agePath g := by
  let B := Real.sqrt (Real.exp (max (1+M) 0*T.val) * ‖g‖^2)
  have bound (t : TimeInterval T) : ‖W.agePath t‖ ≤ B := by
    refine (W.bound t).trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ?_) (sq_nonneg _)))
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) t.property.1).trans
      (mul_le_mul_of_nonneg_left t.property.2 (le_max_right _ _))
  exact green_trace_of_dense_weak_data _ W.agePath g W.terminal W.weakContinuous B
    (Real.sqrt_nonneg _) bound (reverse_green_weak_data φ hφ s l d hd v e M g W b c hc)

theorem reverse_green_energy_time_law
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (l d : C(TimeInterval T, ℝ)) (hd : ∀ t, 0 < d t)
    (v e M : ℝ) (g : CellL2) (W : ReverseClampedEvolution φ hφ s l d v e M g)
    (b c : C(TimeInterval T, CellCoeffs))
    (hc : ∀ t : TimeInterval T, ∀ y : Icc (0:ℝ) 1,
      b t y = (v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      c t y = e/(2*d (timeReverse T t))) :
    ∃ B : GreenFamily T,
      let θ := projIcc 0 T.val T.property
      let F := fun r => B (θ r) (W.ageCurvature r)
      MemLp F 2 (timeMeasure T) ∧
      ∀ t : TimeInterval T,
        cellResolventD2 (W.agePath t-g) = ∫ r in (0:ℝ)..t.val, F r :=
  green_energy_time_law (d.comp (timeReverse T)) (fun t => hd (timeReverse T t))
    b c W.agePath g (reverse_green_trace φ hφ s l d hd v e M g W b c hc) W.ageCurvature
      (W.toCurvaturePath.reconstruction.mono (fun _ h => h.symm))

end KS.Stability
