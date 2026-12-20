import KS.Stability.Flanks.LocalizedBending
import KS.Stability.Reverse.JointQ3Coefficients
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem macro_flank_localized_weak_flux {C B A a Y : ℝ→ℝ} {k k' : ℝ≥0} {l r H : ℝ}
    (lip : LipschitzWith k C) (lb : LipschitzWith k' B) (s : EqOn C (fun x=>A x+a x) (Ioo l r))
    (b : EqOn B A (Ioo l r)) (off : ∀ x,x∉Ioo l r → Y x=0 ∧ deriv Y x=0)
    (cy : ContDiff ℝ 1 Y) (compact : HasCompactSupport Y)
    (dz : ∀ᵐ x ∂volume,DifferentiableAt ℝ (deriv Y) x) (ac : ∀ u v,AbsolutelyContinuousOnInterval (deriv Y) u v)
    (i₂ : MemLp (deriv (deriv Y)) 2 volume)
    (weak : ∀ᵐ x ∂volume,Y x≠0 → 146*(a x)^4+36*(deriv a x)^2≤H) :
    let S:=fun x=>A x+a x
    (∫ x, -(deriv (deriv Y) x+(S x)^2*Y x)^2+(2*(S x*deriv Y x)+deriv S x*Y x)^2+
      (deriv Y x)^2-(S x*Y x)^2)≤ -(5/16:ℝ)*(∫ x,(deriv (deriv Y) x)^2)+
      4104*(∫ x,(A x^2*Y x)^2)+68*(∫ x,(deriv A x*Y x)^2)+(30*H+4)*(∫ x,(Y x)^2) := by
  intro S
  let f:=fun x=>C x-B x
  have lf : LipschitzWith (k+k') f:=lip.sub lb
  have ef : EqOn f a (Ioo l r):=fun x hx=>by dsimp only [f];rw [s hx,b hx];ring
  have N : MemLp Y 2 volume:=cy.continuous.memLp_of_hasCompactSupport compact
  have IB₄ : Integrable (fun x=>(B x^2*Y x)^2):=
    (((lb.continuous.pow 2).mul cy.continuous).memLp_of_hasCompactSupport (p:=2) compact.mul_left).integrable_sq
  have bd : MemLp (deriv B) ∞ volume:=memLp_top_of_bound (aestronglyMeasurable_deriv _ _) k'
    (.of_forall (fun _=>norm_deriv_le_of_lipschitz lb))
  have IB₂ : Integrable (fun x=>(deriv B x*Y x)^2):=(bd.fun_mul N).integrable_sq
  have P:=reverse_joint_q3_coefficients f B Y lf lb N (H/146) (H/36) (by
    filter_upwards [weak] with x hx
    intro nz
    have mem : x∈Ioo l r:=by by_contra h;exact nz (off x h).1
    have E : f =ᶠ[𝓝 x] a:=Filter.mem_of_superset (isOpen_Ioo.mem_nhds mem) (fun u hu=>ef hu)
    rw [E.eq_of_nhds,E.deriv_eq]
    constructor <;> linarith only [hx nz,sq_nonneg (deriv a x),sq_nonneg ((a x)^2)]) IB₄ IB₂
  have eqC : (fun x=>f x+B x)=C:=by funext x;dsimp only [f];ring
  dsimp only at P
  rw [eqC] at P
  have Eq (U V : ℝ→ℝ) (same : EqOn U V (Ioo l r)) (x : ℝ) :
      U x^2*Y x=V x^2*Y x ∧ deriv U x*Y x=deriv V x*Y x:=by
    by_cases h : x∈Ioo l r
    · have E : U =ᶠ[𝓝 x] V:=Filter.mem_of_superset (isOpen_Ioo.mem_nhds h) (fun u hu=>same hu)
      simp only [E.eq_of_nhds,E.deriv_eq,and_self]
    · simp [(off x h).1]
  have sum (x : ℝ) : f x+B x=C x:=congrFun eqC x
  simp only [sum] at P
  have pc:=Eq C S s
  have pb:=Eq B A b
  simp only [fun x=>(pc x).1,fun x=>(pc x).2,fun x=>(pb x).1,fun x=>(pb x).2] at P
  have bend:=macro_flank_localized_bending lip s off cy compact dz ac i₂
  change (∫ x, -(deriv (deriv Y) x+(S x)^2*Y x)^2+(2*(S x*deriv Y x)+deriv S x*Y x)^2+
    (deriv Y x)^2-(S x*Y x)^2)≤ -(5/16:ℝ)*(∫ x,(deriv (deriv Y) x)^2)+513*(∫ x,((S x)^2*Y x)^2)+
    34*(∫ x,(deriv S x*Y x)^2)+4*(∫ x,(Y x)^2) at bend
  have bill : 0≤H*(∫ x,(Y x)^2):=by
    by_cases non : 0≤H
    · exact mul_nonneg non (integral_nonneg (fun _=>sq_nonneg _))
    · have z : ∀ᵐ x ∂volume,(Y x)^2=0:=weak.mono (fun x hx=>by
        by_cases nz : Y x=0
        · simp [nz]
        · exfalso;linarith only [hx nz,lt_of_not_ge non,sq_nonneg (deriv a x),sq_nonneg ((a x)^2)])
      rw [integral_eq_zero_of_ae z,mul_zero]
  linarith only [P.1,P.2,bend,bill]

end KS.Stability
