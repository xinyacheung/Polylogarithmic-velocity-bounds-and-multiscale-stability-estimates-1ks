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

theorem reverse_physical_form_integrable {p dp z : CellL2}
    (H : C1ZeroExtension p dp z) (l w : ℝ) (hw : 0<w)
    (A S : ℝ → ℝ) {K : ℝ≥0} (hA : LipschitzWith K A)
    (same : EqOn A S (Ioo l (l+w))) :
    let Y := fun x : ℝ => (Real.sqrt w)⁻¹*jetRep z ((x-l)/w)
    let D := deriv (deriv Y)
    let _Q := fun x => A x^2*Y x
    let _L := fun x => deriv A x*Y x
    Integrable (fun x => (D x+(S x)^2*Y x)^2-(2*S x*deriv Y x+deriv S x*Y x)^2) ∧
    Integrable (fun x => (deriv Y x)^2-(S x*Y x)^2) := by
  intro Y D Q L
  obtain ⟨dy,d₂,ac,ac₁,N,N₁,N₂,first,_⟩ := reverse_physical_zero_jet H l w hw
  have off (x : ℝ) (hn : x∉Ioo l (l+w)) : Y x=0 ∧ deriv Y x=0 := by
    have hh : (x-l)/w≤0 ∨ 1≤(x-l)/w := by
      by_cases h : x≤l
      · exact Or.inl (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hw.le)
      · apply Or.inr
        apply (le_div_iff₀ hw).mpr
        have := le_of_not_gt (fun hx => hn ⟨lt_of_not_ge h,hx⟩)
        linarith
    obtain ⟨v,d⟩ := H.outside _ hh
    exact ⟨by dsimp only [Y];rw [v,mul_zero],by rw [first,d,mul_zero]⟩
  have hL : MemLp (deriv A) ∞ volume := memLp_top_of_bound (aestronglyMeasurable_deriv _ _) K
    (.of_forall (fun _ => norm_deriv_le_of_lipschitz hA))
  have q := bounded_on_wall_mul (hA.continuous.pow 2) N (fun x hx => (off x (fun y => hx (mem_Icc_of_Ioo y))).1)
  have f := hL.fun_mul (r := 2) N
  have v := bounded_on_wall_mul hA.continuous N₁ (fun x hx => (off x (fun y => hx (mem_Icc_of_Ioo y))).2)
  have p := bounded_on_wall_mul hA.continuous N (fun x hx => (off x (fun y => hx (mem_Icc_of_Ioo y))).1)
  have k := ((N₂.add q).integrable_sq).sub (((v.const_mul 2).add f).integrable_sq)
  have m := N₁.integrable_sq.sub p.integrable_sq
  constructor
  · apply k.congr
    apply Eventually.of_forall
    intro x
    change (D x+A x^2*Y x)^2-(2*(A x*deriv Y x)+deriv A x*Y x)^2=_
    by_cases h : x∈Ioo l (l+w)
    · have eq : A =ᶠ[𝓝 x] S := Filter.mem_of_superset (isOpen_Ioo.mem_nhds h) (fun _ hx => same hx)
      rw [eq.deriv_eq,same h]
      ring
    · simp only [(off x h).1,(off x h).2,mul_zero]
  · apply m.congr
    apply Eventually.of_forall
    intro x
    change (deriv Y x)^2-(A x*Y x)^2=_
    by_cases h : x∈Ioo l (l+w)
    · rw [same h]
    · simp [(off x h).1]
end KS.Stability
