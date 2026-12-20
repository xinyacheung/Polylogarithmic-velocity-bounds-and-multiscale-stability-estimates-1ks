import KS.Stability.PhysicalSpace.ActualFiniteDeepColumnVolume
import KS.Stability.PhysicalSpace.LinearizedHeightFinite
import KS.Stability.PhysicalSpace.LinearizedHeightActualWindowConvergence

open Set Filter MeasureTheory
open scoped NNReal BoundedContinuousFunction

namespace KS.Stability

/-- The actual real primitive in a fixed Galilean frame, with its
actual H¹ trace at the time endpoints. -/
noncomputable def physicalLinearizedHeightGalileanValue
    (s T : ℝ≥0) (P : C(TimeInterval T,H1)) (p s₀ : ℝ) (z : ℝ × ℝ) : ℝ :=
  (h1Representative (P (projIcc 0 (T : ℝ) T.property (z.1-s))) (z.2+p*(z.1-s₀))).re

theorem physicalLinearizedHeightGalileanValue_continuous
    (s T : ℝ≥0) (P : C(TimeInterval T,H1)) (p s₀ : ℝ) :
    Continuous (physicalLinearizedHeightGalileanValue s T P p s₀) := by
  let t := fun z : ℝ × ℝ => projIcc 0 (T : ℝ) T.property (z.1-s)
  let x := fun z : ℝ × ℝ => z.2+p*(z.1-s₀)
  have ht : Continuous t := continuous_projIcc.comp (continuous_fst.sub continuous_const)
  have hx : Continuous x := by dsimp [x]; fun_prop
  exact Complex.continuous_re.comp
    ((h1Representative.continuous.comp (P.continuous.comp ht)).eval hx)

/-- The measured squared real value is exactly the squared norm of
the original actual primitive, by its realness along the whole flow. -/
theorem IsPhysicalLinearizedHeight.galilean_value_sq_eq_norm
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T,H1)) (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P)
    (p s₀ : ℝ) (z : ℝ × ℝ) :
    (physicalLinearizedHeightGalileanValue s T P p s₀ z)^2 =
      ‖h1Representative (P (projIcc 0 (T : ℝ) T.property (z.1-s))) (z.2+p*(z.1-s₀))‖^2 := by
  let t := projIcc 0 (T : ℝ) T.property (z.1-s)
  let x := z.2+p*(z.1-s₀)
  let w := h1Representative (P t) x
  have hw : star w = w := h1Representative_star_fixed (P t) (hP.2.1 t) x
  have hIm : w.im = 0 := by
    have H := congrArg Complex.im hw
    simp only [Complex.star_def,Complex.conj_im] at H
    linarith only [H]
  have hwR : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [hIm])
  change w.re^2 = ‖w‖^2
  conv_rhs => rw [hwR,Complex.norm_real,Real.norm_eq_abs,sq_abs]

/-- Translation back to the physical frame preserves the complete
spatial L² mass of this same real primitive. -/
theorem IsPhysicalLinearizedHeight.galilean_value_L2_mass
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T,H1)) (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P)
    (p s₀ t : ℝ) :
    (∫ x,(physicalLinearizedHeightGalileanValue s T P p s₀ (t,x))^2) =
      ‖h1ToL2 (P (projIcc 0 (T : ℝ) T.property (t-s)))‖^2 := by
  let τ := projIcc 0 (T : ℝ) T.property (t-s)
  calc
    _ = ∫ x,‖h1Representative (P τ) (x+p*(t-s₀))‖^2 := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => hP.galilean_value_sq_eq_norm φ hφ s T P₀ P p s₀ (t,x)
    _ = ∫ x,‖h1Representative (P τ) x‖^2 :=
      integral_add_right_eq_self (fun x => ‖h1Representative (P τ) x‖^2) _
    _ = _ := by
      rw [l2_norm_sq_eq_integral]
      apply integral_congr_ae
      exact (h1Representative_ae (P τ)).mono fun x hx => by
        change ‖h1Representative (P τ) x‖^2 = ‖(h1ToL2 (P τ)) x‖^2
        exact congrArg (fun z : ℂ => ‖z‖^2) hx

/-- The finite geometric payment is applied to the actual primitive
with its common ancestor weight and the current true finite height
weight. The PDE solution is unchanged by the coordinate transformation. -/
theorem IsPhysicalLinearizedHeight.finite_deep_geometric_payment
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0)
    (P₀ : H1) (P : C(TimeInterval T,H1)) (_hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P)
    (p s₀ : ℝ) (B : C(ℝ × ℝ,ℝ))
    {a b u v c d h X θ : ℝ} {K L : NNReal} (hab : a ≤ b) (huv : u ≤ v) (hh : 0 < h)
    (hL : 0 < L) (hX : 0 < X) (hθ : 0 ≤ θ)
    (_hStart : (s : ℝ) ≤ a) (_hEnd : b ≤ (s : ℝ)+T)
    (hT : ∀ y ∈ Icc u v, LipschitzOnWith K
      (fun t => physicalKSGalileanHeight φ hφ p s₀ t y) (Icc a b))
    (hSpace : ∀ t ∈ Icc a b, ∀ y ∈ Icc u v, ∀ z ∈ Icc u v,
      |physicalKSGalileanHeight φ hφ p s₀ t y-physicalKSGalileanHeight φ hφ p s₀ t z| ≤ (L : ℝ)*|y-z|)
    (hB : Icc c d ⊆ Icc (u+4*h*(L : ℝ)) (v-4*h*(L : ℝ)))
    (hDeep : ∀ t ∈ Icc a b, ∀ x ∈ Icc c d, X ≤
      physicalKSGalileanHeight φ hφ p s₀ t x-
        twoFootEnvelopeIn (physicalKSGalileanHeight φ hφ p s₀ t) h u v x) :
    let H := physicalKSGalileanHeight φ hφ p s₀
    let Δ := finiteClippedEnvelopeGap H hab huv h
    let Y := fun z => Real.exp (-(B z+θ*Δ z/2))*physicalLinearizedHeightGalileanValue s T P p s₀ z
    let S := Icc a b ×ˢ Icc c d
    IntegrableOn (fun z => (Y z)^2) S ∧
      (θ/2*(X^2/(8*h^2*(L : ℝ)^2)))*(∫ z in S,(Y z)^2) ≤
        ∫ z in S,θ/2*finiteClippedEnvelopeGeometry H hab huv h z*(Y z)^2 := by
  dsimp only
  let H := physicalKSGalileanHeight φ hφ p s₀
  let Δ := finiteClippedEnvelopeGap H hab huv h
  let Y := fun z => Real.exp (-(B z+θ*Δ z/2))*physicalLinearizedHeightGalileanValue s T P p s₀ z
  let S := Icc a b ×ˢ Icc c d
  have hc := (finiteClippedEnvelopeGeometry_measurable H hab huv hh hT hSpace).1
  have hY : Continuous Y :=
    (Real.continuous_exp.comp ((B.continuous.add ((continuous_const.mul hc).div_const 2)).neg)).mul
      (physicalLinearizedHeightGalileanValue_continuous s T P p s₀)
  have hmass : IntegrableOn (fun z => (Y z)^2) S :=
    (hY.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact ⟨hmass,finiteDeepColumn_volume_payment hab huv hh hL hX hθ hT hSpace hB Y hmass hDeep⟩


end KS.Stability
