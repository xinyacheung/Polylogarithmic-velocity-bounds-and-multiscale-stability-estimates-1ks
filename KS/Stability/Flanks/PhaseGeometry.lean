import KS.Stability.Flanks.ReceiverWindowWings
open Set
namespace KS.Stability

/-- Position of the true left/right sampled feet and every point in
the phase comparison annulus. Both use the same short-foot buffers. -/
theorem macro_flank_phase_geometry {rad h V z : ℝ} (rp : 0<rad) (hp : 0<h)
    (vp : 0<V) (wide : 40*h*V≤rad) :
    let l:=Icc (z-5/2*rad) (z-2*h*V)
    let r:=Icc (z+2*h*V) (z+5/2*rad)
    let left:=fun y=>∀ x,|x-y|≤4*h*V → x∈l
    let right:=fun y=>∀ x,|x-y|≤4*h*V → x∈r
    z-rad∈l ∧ z+rad∈r ∧ l⊆Icc (z-3*rad) (z+3*rad) ∧ r⊆Icc (z-3*rad) (z+3*rad) ∧
    (∀ y,rad⁻¹*(z-y)∈Icc (1:ℝ) 2 → y∈Ioo (z-5/2*rad) (z-2*h*V) ∧ left y) ∧
    (∀ y,(-rad)⁻¹*(z-y)∈Icc (1:ℝ) 2 → y∈Ioo (z+2*h*V) (z+5/2*rad) ∧ right y) ∧
    (∀ y∈Icc (z-2*rad) (z-16*h*V),left y) ∧
    (∀ y∈Icc (z+16*h*V) (z+2*rad),right y) := by
  intro l r left right
  have p:=mul_pos hp vp
  have L (y : ℝ) (hy : y∈Icc (z-2*rad) (z-16*h*V)) : left y:=by
    intro x hx
    constructor <;> linarith only [hy.1,hy.2,(abs_le.mp hx).1,(abs_le.mp hx).2,wide,p]
  have R (y : ℝ) (hy : y∈Icc (z+16*h*V) (z+2*rad)) : right y:=by
    intro x hx
    constructor <;> linarith only [hy.1,hy.2,(abs_le.mp hx).1,(abs_le.mp hx).2,wide,p]
  refine ⟨⟨by linarith only [rp],by linarith only [wide,p]⟩,
    ⟨by linarith only [wide,p],by linarith only [rp]⟩,?_,?_,?_,?_,L,R⟩
  · intro y hy;constructor <;> linarith only [hy.1,hy.2,rp,p]
  · intro y hy;constructor <;> linarith only [hy.1,hy.2,rp,p]
  · intro y hy
    rw [show rad⁻¹*(z-y)=(z-y)/rad by ring] at hy
    have low:=(le_div_iff₀ rp).mp hy.1
    have hi:=(div_le_iff₀ rp).mp hy.2
    exact ⟨⟨by linarith only [hi,rp],by linarith only [low,wide,p]⟩,L y ⟨by linarith only [hi],by linarith only [low,wide,p]⟩⟩
  · intro y hy
    rw [show (-rad)⁻¹*(z-y)=(y-z)/rad by rw [inv_neg];ring] at hy
    have low:=(le_div_iff₀ rp).mp hy.1
    have hi:=(div_le_iff₀ rp).mp hy.2
    exact ⟨⟨by linarith only [low,wide,p],by linarith only [hi,rp]⟩,R y ⟨by linarith only [low,wide,p],by linarith only [hi]⟩⟩
end KS.Stability
