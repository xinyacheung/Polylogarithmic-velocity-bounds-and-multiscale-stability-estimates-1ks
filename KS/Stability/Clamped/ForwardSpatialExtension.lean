import KS.Stability.Reverse.PhysicalCoercivity
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Only the slope extension is changed. The actual compactly supported
weighted field and both of its derivative slots are unchanged. -/
theorem actual_forward_physical_coercivity_local_slope {p dp z : CellL2}
    (H : C1ZeroExtension p dp z) (l w : ℝ) (hw : 0<w)
    (A A₀ : ℝ → ℝ) {K : ℝ≥0} (hA : LipschitzWith K A₀)
    (same : EqOn A₀ A (Ioo l (l+w))) :
    let Y := fun x => (Real.sqrt w)⁻¹*jetRep z ((x-l)/w)
    (∫ x, -(deriv (deriv Y) x+A x^2*Y x)^2+
          (2*(A x*deriv Y x)+deriv A x*Y x)^2+(deriv Y x)^2-(A x*Y x)^2) ≤
      -(5/16:ℝ)*(∫ x,(deriv (deriv Y) x)^2)+
        513*(∫ x,(A x^2*Y x)^2)+34*(∫ x,(deriv A x*Y x)^2)+4*(∫ x,(Y x)^2) := by
  intro Y
  have B := reverse_physical_coercivity H l w hw A₀ hA
  have C := reverse_physical_curvature_mass H l w hw
  change (∫ x,(deriv (deriv Y) x)^2)=w⁻¹^4*‖z‖^2 at C
  obtain ⟨_,_,_,_,_,_,_,first,_⟩ := reverse_physical_zero_jet H l w hw
  have slots (x : ℝ) : A₀ x*deriv Y x=A x*deriv Y x ∧
      A₀ x^2*Y x=A x^2*Y x ∧ deriv A₀ x*Y x=deriv A x*Y x ∧ A₀ x*Y x=A x*Y x := by
    by_cases h : x∈Ioo l (l+w)
    · have eq : A₀ =ᶠ[𝓝 x] A := Filter.mem_of_superset (isOpen_Ioo.mem_nhds h) (fun y hy => same hy)
      exact ⟨by rw [same h],by rw [same h],by rw [eq.deriv_eq],by rw [same h]⟩
    · have o : (x-l)/w≤0 ∨ 1≤(x-l)/w := by
        by_cases hl : x≤l
        · exact Or.inl (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) hw.le)
        · exact Or.inr ((le_div_iff₀ hw).mpr (by
            have R := le_of_not_gt (fun R => h ⟨lt_of_not_ge hl,R⟩)
            linarith))
      obtain ⟨V,D⟩ := H.outside _ o
      have zero : Y x=0 := by dsimp only [Y];rw [V,mul_zero]
      have dzero : deriv Y x=0 := by rw [first,D,mul_zero]
      simp [zero,dzero]
  have sp : (fun x => -(deriv (deriv Y) x+A₀ x^2*Y x)^2+
          (2*(A₀ x*deriv Y x)+deriv A₀ x*Y x)^2+(deriv Y x)^2-(A₀ x*Y x)^2)=
      (fun x => -(deriv (deriv Y) x+A x^2*Y x)^2+
          (2*(A x*deriv Y x)+deriv A x*Y x)^2+(deriv Y x)^2-(A x*Y x)^2) := by
    funext x
    rw [(slots x).1,(slots x).2.1,(slots x).2.2.1,(slots x).2.2.2]
  have q : (fun x => (A₀ x^2*Y x)^2)=(fun x => (A x^2*Y x)^2) := by
    funext x;rw [(slots x).2.1]
  have L : (fun x => (deriv A₀ x*Y x)^2)=(fun x => (deriv A x*Y x)^2) := by
    funext x;rw [(slots x).2.2.1]
  change (∫ x, -(deriv (deriv Y) x+A₀ x^2*Y x)^2+
          (2*(A₀ x*deriv Y x)+deriv A₀ x*Y x)^2+(deriv Y x)^2-(A₀ x*Y x)^2) ≤
    -(5/16:ℝ)*(w⁻¹^4*‖z‖^2)+513*(∫ x,(A₀ x^2*Y x)^2)+34*(∫ x,(deriv A₀ x*Y x)^2)+4*(∫ x,(Y x)^2) at B
  rwa [←C,sp,q,L] at B

end KS.Stability
