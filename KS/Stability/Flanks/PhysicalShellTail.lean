import KS.Stability.Flanks.ShapeCutoff
import KS.Stability.Flanks.PhysicalCenterCaps
open Set MeasureTheory Filter SchwartzMap
open scoped Topology ContDiff
namespace KS.Stability

/-- On the derivative of the main physical cutoff the reference is
within 36 V/(k rad) of the real sampled left or right endpoint. -/
theorem macro_flank_physical_shell_tail {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {t rad z ξ k h V : ℝ} (rp : 0<rad) (hp : 0<h) (vp : 0<V) (wide : 40*h*V≤rad)
    (kp : 0<k) (amp : k^3≤V) (near : |ξ-z|≤rad/2) (Φ : ℝ→ℝ)
    (tail : ∀ x,0≤x → |Φ x+1|≤6*Real.exp (-(1/3:ℝ)*x) ∧ |Φ (-x)-1|≤6*Real.exp (-(1/3:ℝ)*x)) :
    let ψ:=macroFlankShapeCutoff rad z
    let η:=deepWingAsymmetricCutoff (8*h*V) (3*rad/5)
    let m:=physicalTwoFlankCenter φ hφ rad rp t z
    let A:=physicalTwoFlankHalfJump φ hφ rad rp t z
    let L:=physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel rad rp.ne') z) t
    let R:=physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel (-rad) (neg_ne_zero.mpr rp.ne')) z) t
    let S:=fun x=>m+k^3*Φ (k*(x-ξ))
    A=k^3 → ∀ x,deriv (fun y=>(ψ y)^2) x≠0 →
    (1≤η (z-x) ∧ |L-S x|≤36*V/(k*rad)) ∨ (1≤η (x-z) ∧ |R-S x|≤36*V/(k*rad)) := by
  intro ψ η m A L R S jump x nonzero
  obtain ⟨_,_,shape⟩:=macro_flank_shape_cutoff
  obtain ⟨_,_,_,flat,_,_,_,wing⟩:=shape rp hp vp wide z
  have far : rad≤|x-z|:=by
    by_contra! less
    have H : (fun y=>(ψ y)^2)=ᶠ[𝓝 x] fun _=>1:=by
      filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).mem_nhds less] with y hy
      rw [show ψ y=1 from flat y hy.le,one_pow]
    exact nonzero (H.deriv_eq.trans (deriv_const x 1))
  have lr₁ : L=m+k^3:=by change (L-R)/2=k^3 at jump;change L=(L+R)/2+k^3;linarith
  have lr₂ : R=m-k^3:=by change (L-R)/2=k^3 at jump;change R=(L+R)/2-k^3;linarith
  have price (y : ℝ) (hy : k*rad/2≤y) : k^3*(6*Real.exp (-(1/3:ℝ)*y))≤36*V/(k*rad):=by
    have kr:=mul_pos kp rp
    have H:=Real.add_one_le_exp (y/3)
    have den : k*rad≤6*Real.exp (y/3):=by linarith only [H,hy]
    rw [show -(1/3:ℝ)*y= -(y/3) by ring,Real.exp_neg]
    apply (le_div_iff₀ kr).mpr
    apply (le_of_mul_le_mul_right _ (Real.exp_pos (y/3)))
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left den (pow_nonneg kp.le 3),mul_le_mul_of_nonneg_right amp (Real.exp_pos (y/3)).le]
  rcases wing x 1 (by decide) (Or.inr nonzero) with ⟨left,hl⟩|⟨right,hr⟩
  · left;refine ⟨hl.ge,?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr left)] at far
    have ylo:=mul_le_mul_of_nonneg_left (show rad/2≤ξ-x by linarith only [far,(abs_le.mp near).1]) kp.le
    have hy : k*rad/2≤k*(ξ-x):=by linarith only [ylo]
    have hn:= (tail _ (by linarith only [hy,mul_pos kp rp] : 0≤k*(ξ-x))).2
    rw [show -(k*(ξ-x))=k*(x-ξ) by ring] at hn
    rw [lr₁,show m+k^3-S x= -(k^3*(Φ (k*(x-ξ))-1)) by dsimp only [S];ring,abs_neg,abs_mul,abs_of_nonneg (pow_nonneg kp.le 3)]
    exact (mul_le_mul_of_nonneg_left hn (pow_nonneg kp.le 3)).trans (price _ hy)
  · right;refine ⟨hr.ge,?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr right.le)] at far
    have ylo:=mul_le_mul_of_nonneg_left (show rad/2≤x-ξ by linarith only [far,(abs_le.mp near).2]) kp.le
    have hy : k*rad/2≤k*(x-ξ):=by linarith only [ylo]
    have hn:= (tail _ (by linarith only [hy,mul_pos kp rp] : 0≤k*(x-ξ))).1
    rw [lr₂,show m-k^3-S x= -(k^3*(Φ (k*(x-ξ))+1)) by dsimp only [S];ring,abs_neg,abs_mul,abs_of_nonneg (pow_nonneg kp.le 3)]
    exact (mul_le_mul_of_nonneg_left hn (pow_nonneg kp.le 3)).trans (price _ hy)
end KS.Stability
