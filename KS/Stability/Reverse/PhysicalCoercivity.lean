import KS.Stability.Reverse.PhysicalCurvatureMass
import KS.Stability.Estimates.WholeLineWeakFlux
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct ENNReal
namespace KS.Stability

private theorem bounded_on_wall_mul {l w : ℝ} {F f : ℝ → ℝ} (hF : Continuous F)
    (hf : MemLp f 2 volume) (off : ∀ x,x∉Icc l (l+w) → f x=0) :
    MemLp (fun x => F x*f x) 2 volume := by
  let S := Icc l (l+w)
  obtain ⟨K,b⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := S) hF.continuousOn
  have K₀ : MemLp (S.indicator F) ∞ volume := by
    apply memLp_top_of_bound (hF.measurable.indicator measurableSet_Icc).aestronglyMeasurable (max 0 K)
    apply Eventually.of_forall
    intro x
    change ‖S.indicator F x‖≤max 0 K
    by_cases h : x∈S
    · simpa only [indicator_of_mem h] using (b x h).trans (le_max_right 0 K)
    · rw [indicator_of_notMem h,norm_zero]
      exact le_max_left _ _
  apply (K₀.fun_mul hf).ae_eq
  apply Eventually.of_forall
  intro x
  by_cases h : x∈S
  · simp [h]
  · simp [h,off x h]

theorem reverse_physical_coercivity {p dp z : CellL2}
    (H : C1ZeroExtension p dp z) (l w : ℝ) (hw : 0<w)
    (A : ℝ → ℝ) {K : ℝ≥0} (hA : LipschitzWith K A) :
    let Y := fun x : ℝ => (Real.sqrt w)⁻¹*jetRep z ((x-l)/w)
    let D := deriv (deriv Y)
    let Q := fun x => A x^2*Y x
    let L := fun x => deriv A x*Y x
    (∫ x, -(D x+Q x)^2+(2*(A x*deriv Y x)+L x)^2+(deriv Y x)^2-(A x*Y x)^2) ≤
      -(5/16:ℝ)*(w⁻¹^4*‖z‖^2)+513*(∫ x,(Q x)^2)+34*(∫ x,(L x)^2)+4*(∫ x,(Y x)^2) := by
  intro Y D Q L
  obtain ⟨dy,d₂,ac,ac₁,N,N₁,N₂,first,_⟩ := reverse_physical_zero_jet H l w hw
  have off (x : ℝ) (hn : x∉Icc l (l+w)) : Y x=0 ∧ deriv Y x=0 := by
    have hh : (x-l)/w≤0 ∨ 1≤(x-l)/w := by
      by_cases h : x≤l
      · exact Or.inl (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hw.le)
      · apply Or.inr
        apply (le_div_iff₀ hw).mpr
        have := le_of_not_ge (fun hx => hn ⟨le_of_not_ge h,hx⟩)
        linarith
    obtain ⟨v,d⟩ := H.outside _ hh
    exact ⟨by dsimp only [Y];rw [v,mul_zero],by rw [first,d,mul_zero]⟩
  have hL : MemLp (deriv A) ∞ volume := memLp_top_of_bound (aestronglyMeasurable_deriv _ _) K
    (.of_forall (fun _ => norm_deriv_le_of_lipschitz hA))
  have C := spatial_coercivity A Y hA dy d₂ ac ac₁ N N₁ N₂
    (bounded_on_wall_mul (hA.continuous.pow 2) N (fun x hx => (off x hx).1))
    (hL.fun_mul N)
    (bounded_on_wall_mul hA.continuous N₁ (fun x hx => (off x hx).2))
    (bounded_on_wall_mul hA.continuous N (fun x hx => (off x hx).1))
  have Z := reverse_physical_curvature_mass H l w hw
  change (∫ x,(D x)^2)=_ at Z
  change _≤-(5/16:ℝ)*(∫ x,(D x)^2)+513*(∫ x,(Q x)^2)+34*(∫ x,(L x)^2)+4*(∫ x,(Y x)^2) at C
  rw [Z] at C
  exact C
end KS.Stability
