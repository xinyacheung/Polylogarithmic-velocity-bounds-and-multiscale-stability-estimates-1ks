import KS.Stability.Estimates.WholeLineWeakFlux
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem macro_flank_localized_bending {C S Y : ℝ→ℝ} {k : ℝ≥0} {l r : ℝ}
    (lip : LipschitzWith k C) (eq : EqOn C S (Ioo l r))
    (off : ∀ x,x∉Ioo l r → Y x=0 ∧ deriv Y x=0) (cy : ContDiff ℝ 1 Y) (compact : HasCompactSupport Y)
    (dz : ∀ᵐ x ∂volume,DifferentiableAt ℝ (deriv Y) x) (ac : ∀ a b,AbsolutelyContinuousOnInterval (deriv Y) a b)
    (i₂ : MemLp (deriv (deriv Y)) 2 volume) :
    (∫ x, -(deriv (deriv Y) x+(S x)^2*Y x)^2+(2*(S x*deriv Y x)+deriv S x*Y x)^2+
      (deriv Y x)^2-(S x*Y x)^2)≤ -(5/16:ℝ)*(∫ x,(deriv (deriv Y) x)^2)+
      513*(∫ x,((S x)^2*Y x)^2)+34*(∫ x,(deriv S x*Y x)^2)+4*(∫ x,(Y x)^2) := by
  have N : MemLp Y 2 volume:=cy.continuous.memLp_of_hasCompactSupport compact
  have dcy:=cy.continuous_deriv (by decide)
  have N₁ : MemLp (deriv Y) 2 volume:=dcy.memLp_of_hasCompactSupport compact.deriv
  have L : MemLp (deriv C) ∞ volume:=memLp_top_of_bound (aestronglyMeasurable_deriv _ _) k
    (.of_forall (fun _=>norm_deriv_le_of_lipschitz lip))
  have est:=spatial_coercivity C Y lip (cy.differentiable (by decide)) dz
    (fun _ _=>cy.contDiffOn.absolutelyContinuousOnInterval) ac N N₁ i₂
    (((lip.continuous.pow 2).mul cy.continuous).memLp_of_hasCompactSupport compact.mul_left)
    (L.fun_mul N) ((lip.continuous.mul dcy).memLp_of_hasCompactSupport compact.deriv.mul_left)
    ((lip.continuous.mul cy.continuous).memLp_of_hasCompactSupport compact.mul_left)
  have P (x : ℝ) : C x^2*Y x=S x^2*Y x ∧ deriv C x*Y x=deriv S x*Y x ∧
      C x*deriv Y x=S x*deriv Y x ∧ C x*Y x=S x*Y x:=by
    by_cases h : x∈Ioo l r
    · have E : C =ᶠ[𝓝 x] S:=Filter.mem_of_superset (isOpen_Ioo.mem_nhds h) (fun u hu=>eq hu)
      simp only [E.eq_of_nhds,E.deriv_eq,and_self]
    · simp only [(off x h).1,(off x h).2,mul_zero,and_self]
  simpa only [fun x=>(P x).1,fun x=>(P x).2.1,fun x=>(P x).2.2.1,fun x=>(P x).2.2.2] using est
end KS.Stability
