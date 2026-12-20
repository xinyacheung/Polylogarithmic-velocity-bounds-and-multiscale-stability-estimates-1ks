import KS.Stability.FiniteIntervals.HLTrueFlankAnchors
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- Two attained true wing values transfer a normalized bound throughout
the physical sample supports to the actual midpoint and half jump. -/
theorem separated_scale_receiver_long_wing_samples {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {M t k R ξ m d q B : ℝ} (vp : 0<M) (ht : 0<t) (kp : 0<k) (rp : 0<R)
    (kr : k*R≤M^d) (decay : q*Real.log M≤k*R/3)
    (Φ : ℝ→ℝ) (far : ∀ z,0≤z → |Φ z+1|≤6*Real.exp (-(1/3:ℝ)*z) ∧ |Φ (-z)-1|≤6*Real.exp (-(1/3:ℝ)*z)) :
    let U:=physicalKSHeightSlope φ hφ t
    let f:=fun y=>(U (ξ+k⁻¹*y)-m)/k^3-Φ y
    (∀ y,|y|≤2*M^d → |f y|≤B*M^(-q)) →
    let E:=k^3*((B+6)*M^(-q))
    |physicalTwoFlankCenter φ hφ R rp t ξ-m|≤E ∧
    |physicalTwoFlankHalfJump φ hφ R rp t ξ-k^3|≤E := by
  intro U f cmp E
  let a:=physicalTwoFlankHalfJump φ hφ R rp t ξ
  let v:=physicalTwoFlankCenter φ hφ R rp t ξ
  obtain ⟨x,hx,z,hz,l,r⟩:=finite_HL_true_flank_anchors φ hφ ht rp ξ
  change U x=v+a at l;change U z=v-a at r
  let L:=k*(x-ξ)
  let P:=k*(z-ξ)
  have Lb : -(2*(k*R))≤L ∧ L≤ -(k*R):=by
    obtain ⟨x1,x2⟩:=hx
    dsimp only [L];constructor <;> nlinarith only [mul_le_mul_of_nonneg_left x1 kp.le,mul_le_mul_of_nonneg_left x2 kp.le]
  have Pb : k*R≤P ∧ P≤2*(k*R):=by
    obtain ⟨z1,z2⟩:=hz
    dsimp only [P];constructor <;> nlinarith only [mul_le_mul_of_nonneg_left z1 kp.le,mul_le_mul_of_nonneg_left z2 kp.le]
  have rad:=mul_pos kp rp
  have LN : L≤0:=by linarith only [Lb.2,rad]
  have PN : 0≤P:=rad.le.trans Pb.1
  have lim (y : ℝ) (yy : k*R≤y) : Real.exp (-(1/3:ℝ)*y)≤M^(-q):=by
    rw [Real.rpow_def_of_pos vp];apply Real.exp_le_exp.mpr
    nlinarith only [decay,yy]
  have tailsL:=((far (-L) (neg_nonneg.mpr LN)).2).trans (mul_le_mul_of_nonneg_left (lim (-L) (by linarith only [Lb.2])) (by norm_num))
  rw [neg_neg] at tailsL
  have tailsP:=(far P PN).1.trans (mul_le_mul_of_nonneg_left (lim P Pb.1) (by norm_num))
  have L0:=cmp L (by rw [abs_of_nonpos LN];linarith only [Lb.1,kr])
  have P0:=cmp P (by rw [abs_of_nonneg PN];linarith only [Pb.2,kr])
  have back (y : ℝ) : ξ+k⁻¹*(k*(y-ξ))=y:=by field_simp;ring
  change |(U (ξ+k⁻¹*(k*(x-ξ)))-m)/k^3-Φ L|≤_ at L0
  change |(U (ξ+k⁻¹*(k*(z-ξ)))-m)/k^3-Φ P|≤_ at P0
  rw [back,l] at L0;rw [back,r] at P0
  have ap:=pow_pos kp 3
  have hl : |(v+a-m)/k^3-1|≤(B+6)*M^(-q):=by linarith only [abs_sub_le ((v+a-m)/k^3) (Φ L) 1,L0,tailsL]
  have hr : |(v-a-m)/k^3+1|≤(B+6)*M^(-q):=by
    have ts:=abs_sub_le ((v-a-m)/k^3) (Φ P) (-1)
    rw [sub_neg_eq_add,sub_neg_eq_add] at ts;linarith only [ts,P0,tailsP]
  have hL:=abs_le.mp hl
  have hR:=abs_le.mp hr
  have p1:=mul_le_mul_of_nonneg_right hL.1 ap.le
  have p2:=mul_le_mul_of_nonneg_right hL.2 ap.le
  have q1:=mul_le_mul_of_nonneg_right hR.1 ap.le
  have q2:=mul_le_mul_of_nonneg_right hR.2 ap.le
  rw [sub_mul,div_mul_cancel₀ _ ap.ne',one_mul] at p1 p2
  simp only [add_mul,div_mul_cancel₀ _ ap.ne',one_mul] at q1 q2
  change |v-m|≤E ∧ |a-k^3|≤E
  dsimp only [E]
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith only [p1,p2,q1,q2]

end KS.Stability
