import KS.Stability.JointWalls.NodalClip
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
private theorem nodal_contact {f g : ℝ→ℝ} {a s t : ℝ} (hf : HasDerivAt f s a)
    (hg : HasDerivAt g t a) (ord : ∀ x,f x≤g x) (eqn : f a=g a) : s=t := by
  have H : IsLocalMin (fun x=>g x-f x) a:=Filter.Eventually.of_forall (fun x=>by
    change g a-f a≤g x-f x
    rw [eqn,sub_self]
    exact sub_nonneg.mpr (ord x))
  linarith only [H.hasDerivAt_eq_zero (hg.fun_sub hf)]

/-- Almost-everywhere weak-chain inequality at any simultaneous
differentiability point. The contact argument covers equality at
the clipping threshold, either jet zero and the joint zero. -/
theorem joint_wall_nodal_clip_variation (Y : ℝ→ℝ) {ℓ x : ℝ} (lp : 0<ℓ)
    (y' : DifferentiableAt ℝ Y x) (v' : DifferentiableAt ℝ (deriv Y) x) :
    let v:=deriv Y
    let d:=fun z=>jointWallNodalClip (Y z) (ℓ*v z)
    let F:=fun z=>(d z)^2
    let G:=fun z=>d z*|d z|
    DifferentiableAt ℝ F x → DifferentiableAt ℝ G x →
    |deriv F x|≤deriv G x+4*ℓ^2*|v x*deriv v x| := by
  intro v d F G df dg
  have val (z : ℝ) : F z=min ((Y z)^2) ((ℓ*v z)^2):=joint_wall_nodal_clip_sq ..
  have mag (z : ℝ) : |G z|=F z:=by
    dsimp only [G,F]
    rw [abs_mul,abs_abs,←pow_two,sq_abs]
  have sg:=joint_wall_nodal_clip_sign (Y x) (ℓ*v x)
  change (0≤d x → 0≤Y x*(ℓ*v x)) ∧ (d x≤0 → Y x*(ℓ*v x)≤0) at sg
  rw [show Y x*(ℓ*v x)=ℓ*(Y x*v x) by ring] at sg
  have choices : deriv F x=2*Y x*v x ∨ deriv F x=2*ℓ^2*(v x*deriv v x):=by
    rcases le_total ((Y x)^2) ((ℓ*v x)^2) with h|h
    · left
      have S:=nodal_contact df.hasDerivAt (y'.hasDerivAt.pow 2)
        (fun z=>(val z).le.trans (min_le_left ..)) ((val x).trans (min_eq_left h))
      simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one,v] using S
    · right
      have S:=nodal_contact df.hasDerivAt ((v'.hasDerivAt.const_mul ℓ).pow 2)
        (fun z=>(val z).le.trans (min_le_right ..)) ((val x).trans (min_eq_right h))
      change deriv F x=2*(ℓ*v x)^1*(ℓ*deriv v x) at S
      rw [S]
      ring
  have cost : 0≤(4:ℝ)*ℓ^2*|v x*deriv v x|:=by positivity
  have bd (H : deriv F x=2*ℓ^2*(v x*deriv v x)) :
      |deriv F x|=2*ℓ^2*|v x*deriv v x|:=by
    rw [H,abs_mul,abs_of_nonneg (by positivity : 0≤(2:ℝ)*ℓ^2)]
  rcases le_total 0 (d x) with pos|neg
  · have eqn : G x=F x:=by dsimp only [G,F];rw [abs_of_nonneg pos,pow_two]
    have same:=nodal_contact dg.hasDerivAt df.hasDerivAt (fun z=>(le_abs_self _).trans (mag z).le) eqn
    rw [same]
    rcases choices with h|h
    · have hp : 0≤Y x*v x:=by
        by_contra! hlt
        exact (mul_neg_of_pos_of_neg lp hlt).not_ge (sg.1 pos)
      rw [abs_of_nonneg (by rw [h];linarith only [hp] : 0≤deriv F x)]
      linarith only [cost]
    · linarith only [bd h,neg_le_abs (deriv F x)]
  · have eqn : -F x=G x:=by dsimp only [G,F];rw [abs_of_nonpos neg];ring
    have same:=nodal_contact df.hasDerivAt.neg dg.hasDerivAt
      (fun z=>by change -F z≤G z;rw [←mag z];exact neg_abs_le _) eqn
    change -deriv F x=deriv G x at same
    rw [←same]
    rcases choices with h|h
    · have hp : Y x*v x≤0:=by
        by_contra! hlt
        exact (mul_pos lp hlt).not_ge (sg.2 neg)
      rw [abs_of_nonpos (by rw [h];linarith only [hp] : deriv F x≤0)]
      linarith only [cost]
    · linarith only [bd h,le_abs_self (deriv F x)]
end KS.Stability