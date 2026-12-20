import KS.Stability.SeparatedScales.ReceiverStrongCutGeometry

open Set MeasureTheory
namespace KS.Stability

/-- A single macro plateau covers the lattice shoulder, the fitted core and
the larger affine-calibration interval, even when the actual phase and the
nonweak observation occur at different points of this macro patch. -/
theorem separated_scale_receiver_phase_plateau
    {rad R k L H ℓ a mark ξ X : ℝ} (_rp : 0<R) (kp : 0<k) (r8 : 8≤rad)
    (rs : R≤1) (H0 : 0≤H) (hs : H/k≤1) (ls : L/k≤1) (ell : ℓ≤1)
    (near : |ξ-mark|≤rad/2) (observe : |X-mark|≤rad/2) (active : |X-a|≤R)
    (ψ : ℝ→ℝ) (plateau : ∀ x,|x-mark|≤rad → ψ x=1) :
    let l:=min (a-2*R) (ξ-H/k)
    let u:=max (a+2*R) (ξ+H/k)
    let pre:=mark-rad
    let post:=mark+rad
    pre≤l ∧ u+ℓ≤post ∧ pre≤ξ-L/k ∧ ξ+L/k≤post ∧
    (∀ x∈Ioo (ξ-L/k) (ξ+L/k),ψ x=1) ∧
    (∀ y, |y|≤L → (ψ (ξ+k⁻¹*y))^2=1) ∧
    ∀ x,x∈Icc l (ξ-H/k) ∨ x∈Icc (ξ+H/k) u → ∀ y∈Ioo x (x+ℓ),ψ y=1 := by
  intro l u pre post
  obtain ⟨n₁,n₂⟩:=abs_le.mp near
  obtain ⟨o₁,o₂⟩:=abs_le.mp observe
  obtain ⟨a₁,a₂⟩:=abs_le.mp active
  have ll : pre≤l:=le_min (by dsimp only [pre];linarith) (by dsimp only [pre];linarith)
  have ul : u+ℓ≤post:=by
    apply add_le_of_le_sub_right
    exact max_le (by dsimp only [post];linarith) (by dsimp only [post];linarith)
  have lc : pre≤ξ-L/k:=by dsimp only [pre];linarith
  have uc : ξ+L/k≤post:=by dsimp only [post];linarith
  have flat (x:ℝ) (h: x∈Icc pre post):ψ x=1:=plateau x (abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩)
  refine ⟨ll,ul,lc,uc,fun x hx=>flat x ⟨lc.trans hx.1.le,hx.2.le.trans uc⟩,?_,?_⟩
  · intro y hy
    have mag : |k⁻¹*y|≤L/k:=by
      rw [abs_mul,abs_of_pos (inv_pos.mpr kp),div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr kp.le)
    obtain ⟨lo,hi⟩:=abs_le.mp mag
    rw [flat _ ⟨by linarith only [lc,lo],by linarith only [uc,hi]⟩];norm_num
  · intro x hx y hy
    have hh : ξ-H/k≤ξ+H/k:=by linarith only [div_nonneg H0 kp.le]
    have low : l≤x:=hx.elim (fun h=>h.1) (fun h=>(min_le_right ..).trans (hh.trans h.1))
    have high : x≤u:=hx.elim (fun h=>h.2.trans (hh.trans (le_max_right ..))) (fun h=>h.2)
    exact flat y ⟨ll.trans (low.trans hy.1.le),(hy.2.le.trans (add_le_add high (le_refl ℓ))).trans ul⟩

end KS.Stability

