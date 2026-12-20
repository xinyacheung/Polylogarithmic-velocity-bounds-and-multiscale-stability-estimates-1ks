import KS.Stability.Localization.InteractionCurrent
open Set
namespace KS.Stability
/-- Additional true spatial current after one integration by parts of the
two remaining cubic-derivative terms. Only second jets enter this correction. -/
noncomputable def localInteractionCorrection (ν : ℝ) (ψ ψ' A : ℝ→ℝ) (u v : ℕ→ℝ→ℝ) (x : ℝ) : ℝ :=
  ν*(ψ x*(v 0 x-u 0 x)^2/2*(v 2 x+u 2 x)+ψ' x*A x*(v 0 x*v 2 x-u 0 x*u 2 x))
/-- Exact lower-jet bulk after extracting the positive fourth increment.
Its four summands are the fourth-order remainder, second-order terms,
translated source and cubic cutoff flux. -/
noncomputable def localInteractionRemainder (ν η ψ ψ' ψ'' A : ℝ) (u v : ℕ→ℝ) : ℝ :=
  let a := v 0-u 0
  let d := v 2+u 2
  let e := v 1*v 2-u 1*u 2
  let f := v 0*v 2-u 0*u 2
  ν*(-ψ'*a^2/2*d-ψ*a*((v 1-u 1)*d+e)-ψ''*A*f-ψ'*a*f-2*ψ'*A*e)+
  η*(ψ*a^2/2*(v 1+u 1)+ψ'*A*(v 0*v 1-u 0*u 1))+
  ψ*A*((-ν*(v 2)^2+η*(v 1)^2)-(-ν*(u 2)^2+η*(u 1)^2))+
  ψ'*A*((v 0)^3-(u 0)^3)/3
theorem local_interaction_reduce (ν η x : ℝ) (ψ ψ' A : ℝ→ℝ) (ψ'' : ℝ)
    (u v : ℕ→ℝ→ℝ) (hψ : HasDerivAt ψ (ψ' x) x) (hψ' : HasDerivAt ψ' ψ'' x)
    (hA : HasDerivAt A (v 0 x-u 0 x) x)
    (hu : ∀ i<3,HasDerivAt (u i) (u (i+1) x) x)
    (hv : ∀ i<3,HasDerivAt (v i) (v (i+1) x) x) :
    let U := fun i => u i x
    let V := fun i => v i x
    let a := V 0-U 0
    let f := fun j : ℕ→ℝ => (j 0)^2/2+ν*j 3+η*j 1
    let g := fun j : ℕ→ℝ => (j 0)^3/3+ν*(j 0*j 3-j 1*j 2)+η*j 0*j 1
    let D := fun j : ℕ→ℝ => -ν*(j 2)^2+η*(j 1)^2
    let B := ψ x*(a*(g V-g U)-(f V-f U)*((V 0)^2/2-(U 0)^2/2)+A x*(D V-D U))+ψ' x*A x*(g V-g U)
    HasDerivAt (localInteractionCorrection ν ψ ψ' A u v)
      (B-ψ x*a^4/12-localInteractionRemainder ν η (ψ x) (ψ' x) ψ'' (A x) U V) x := by
  intro U V a f g D B
  have du := hu 0 (by decide)
  have dv := hv 0 (by decide)
  have pu := hu 2 (by decide)
  have pv := hv 2 (by decide)
  have L := (((hψ.mul ((dv.sub du).pow 2)).div_const 2).mul (pv.add pu))
  have R := (hψ'.mul hA).mul ((dv.mul pv).sub (du.mul pu))
  convert (L.add R).const_mul ν using 1 <;> try rfl
  dsimp only [U,V,a,f,g,D,B,localInteractionRemainder]
  norm_num; ring
end KS.Stability
