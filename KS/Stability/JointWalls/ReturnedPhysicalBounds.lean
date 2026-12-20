import KS.Stability.JointWalls.ReturnedCurvature
import KS.Stability.JointWalls.ReturnedGradient
import KS.Stability.Reverse.PhysicalCurvatureMass
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct ENNReal
namespace KS.Stability
private theorem returned_wall_mul {l w : ℝ} {F f : ℝ → ℝ} (hF : Continuous F)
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

theorem joint_wall_returned_physical_bounds {p dp z : CellL2}
    (H : C1ZeroExtension p dp z) (l w : ℝ) (hw : 0<w)
    (A S : ℝ → ℝ) {K : ℝ≥0} (hA : LipschitzWith K A) (same : EqOn A S (Ioo l (l+w))) :
    let Y := fun x : ℝ => (Real.sqrt w)⁻¹*jetRep z ((x-l)/w)
    let D := deriv (deriv Y)
    let T := fun x => S x*deriv Y x
    let Q := fun x => S x^2*Y x
    let L := fun x => deriv S x*Y x
    (∫ x,(deriv Y x-S x*Y x)^2)≤(∫ x,(D x)^2)/8+9*(∫ x,(Y x)^2)+(∫ x,(Q x)^2) ∧
    (∫ x,(D x-2*T x+Q x-L x)^2)≤5*(∫ x,(D x)^2)+3*(513*(∫ x,(Q x)^2)+34*(∫ x,(L x)^2)) := by
  intro Y D T Q L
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
  have q := returned_wall_mul (hA.continuous.pow 2) N (fun x hx => (off x (fun y => hx (mem_Icc_of_Ioo y))).1)
  have f := hL.fun_mul (r := 2) N
  have v := returned_wall_mul hA.continuous N₁ (fun x hx => (off x (fun y => hx (mem_Icc_of_Ioo y))).2)
  have p := returned_wall_mul hA.continuous N (fun x hx => (off x (fun y => hx (mem_Icc_of_Ioo y))).1)
  have eqQ (x : ℝ) : A x^2*Y x=Q x := by
    by_cases h : x∈Ioo l (l+w)
    · rw [same h]
    · simp [Q,(off x h).1]
  have eqL (x : ℝ) : deriv A x*Y x=L x := by
    by_cases h : x∈Ioo l (l+w)
    · have eq : A =ᶠ[𝓝 x] S := Filter.mem_of_superset (isOpen_Ioo.mem_nhds h) (fun _ hx => same hx)
      exact congrArg (fun z => z*Y x) eq.deriv_eq
    · simp [L,(off x h).1]
  have eqT (x : ℝ) : A x*deriv Y x=T x := by
    by_cases h : x∈Ioo l (l+w)
    · rw [same h]
    · simp [T,(off x h).2]
  have eqP (x : ℝ) : A x*Y x=S x*Y x := by
    by_cases h : x∈Ioo l (l+w)
    · rw [same h]
    · simp [(off x h).1]
  have g := joint_wall_returned_gradient A Y dy d₂ ac ac₁ N N₁ N₂ p q
  have h := joint_wall_returned_curvature A Y hA dy d₂ ac ac₁ q f v N₁ N₂
  dsimp only at h
  simp only [eqT,eqQ,eqL] at h
  simp only [eqQ,eqP] at g
  exact ⟨g,h⟩
end KS.Stability