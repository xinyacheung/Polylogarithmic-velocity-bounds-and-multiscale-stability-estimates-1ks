import KS.Stability.Estimates.FullTangentFromPrimitive
import KS.Stability.Estimates.UniformBackgroundK
import KS.Stability.Estimates.PairCostSingleExp
open Set MeasureTheory
open scoped NNReal
namespace KS.Stability

/-- Long-time primitive hypothesis at the fixed initial time two. -/
def PrimitiveRate (R : ℝ≥0) (B β : ℝ) : Prop :=
  ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ), ‖h1D1 φ‖ ≤ (R:ℝ) →
    ∀ (A : ℝ≥0) (r : TimeInterval A) (V : H1) (P : C(TimeInterval A,H1)),
      IsPhysicalLinearizedHeight φ hφ 2 A V P →
      (∃ L M : ℝ, ∀ᵐ x ∂volume, x ∉ Icc L M → h1ToL2 V x=0) →
      ‖h1ToL2 (P r)‖ ≤ B*Real.exp (β*r.val)*‖h1ToL2 V‖

theorem uniform_long_tangent (R : ℝ≥0) (b γ : ℝ) (hb : 0 ≤ b) (hγ : 0 ≤ γ)
    (H : PrimitiveRate R b γ) :
    ∃ C β : ℝ, 0 ≤ C ∧ 0 ≤ β ∧ ∀ (t : ℝ≥0), 4 ≤ t →
      ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ), ‖h1D1 φ‖ ≤ (R:ℝ) →
      ∀ f : realL2Space, ∃ Z : H2,
        h2ToL2 Z = slopeU φ hφ 0 t f (terminalTime t) ∧ h2N2 Z ≤ C*Real.exp (β*t.val)*‖f‖ := by
  obtain ⟨d,hd,hcap⟩ := uniform_background_k R
  let D := max d b
  let β := max 1 γ
  let L := finiteMildLipschitzConstant 2 (R+1)
  have hD : 1 ≤ D := hd.trans (le_max_left ..)
  have hβ : 1 ≤ β := le_max_left .. 
  have hL : 0 ≤ L := zero_le_one.trans (one_le_finiteMildLipschitzConstant ..)
  refine ⟨2000*(4+3*1536*140)*L*D^9,9*β,by positivity,by positivity,?_⟩
  intro t ht φ hφ hR f
  let k := d*Real.exp t.val
  obtain ⟨hk,hc⟩ := hcap t.val t.property
  let l := slopeNaturalLag k
  have hl := (slope_natural_lag k hk).2.1
  let a : ℝ≥0 := ⟨t.val-2-2*l.val,by linarith only [show (4:ℝ) ≤ t.val from ht,show l.val ≤ 1 from hl]⟩
  let A := a+l
  let T := A+l
  have he : 2+T=t := Subtype.ext (by change 2+(t.val-2-2*l.val+l.val+l.val)=t.val; ring)
  have hA : A.val ≤ t.val := by rw [← he]; change A.val ≤ 2+(A.val+l.val); linarith only [show 0 ≤ l.val from l.property]
  let W := 24+116*k^4*A.val
  let B := b*Real.exp (γ*t.val)
  have hW : 24 ≤ W := le_add_of_nonneg_right (mul_nonneg (by positivity) A.property)
  have hB : 0 ≤ B := mul_nonneg hb (Real.exp_pos _).le
  obtain ⟨Z,hZ,HZ⟩ := full_tangent_from_primitive φ hφ R hR 2 a (by norm_num) k hk W B hW hB
    (le_add_of_nonneg_left (by norm_num)) (fun v hv => hc φ hφ hR v
      ⟨(by norm_num : (1:ℝ) ≤ 2).trans hv.1,hv.2.trans_eq (congrArg NNReal.toReal he)⟩)
    (by
      intro V P hp hv
      let r := shiftTime (show a+l ≤ A from le_rfl) (initialTime l)
      have hr : r.val ≤ t.val := r.property.2.trans hA
      exact (H φ hφ hR A r V P hp hv).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr hγ)) hb) (norm_nonneg _))) f
  have Hc := pair_cost_single_exp D β L hD hβ hL t.val k W B t.property (zero_le_one.trans hk)
    (show 0 ≤ W by linarith) hB
    (mul_le_mul (le_max_left d b) (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hβ t.property] : t.val ≤ β*t.val)) (Real.exp_pos _).le (zero_le_one.trans hD))
    (mul_le_mul (le_max_right d b) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right 1 γ) t.property)) (Real.exp_pos _).le (zero_le_one.trans hD))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hA (by positivity)))
  refine ⟨Z,?_,HZ.trans (mul_le_mul_of_nonneg_right Hc (norm_nonneg _))⟩
  exact hZ.trans (congrArg (fun τ : ℝ≥0 => slopeU φ hφ 0 τ f (terminalTime τ)) he)

end KS.Stability