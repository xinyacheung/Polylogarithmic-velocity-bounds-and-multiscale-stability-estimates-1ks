import KS.Stability.Localization.BackwardActionBoundary
import KS.Stability.Localization.BoundaryActionSpaceModulus
open Set
namespace KS.Stability
/-- Fixed physical geometry for the late-time estimate. The velocity
slope bound depends only on the common height cap, including as the
terminal time is approached from below. -/
theorem local_late_height_from_contact (O : ℝ) (op : 0≤O) :
    ∃ B : ℝ,0<B ∧ ∀ (F : ℝ × ℝ → ℝ) (t : ℝ),-(1/4)≤t → t≤0 →
    let A := -(3/4:ℝ)
    let l := -(1/4:ℝ)
    let h := (1/4:ℝ)
    let S := Icc A t ×ˢ Icc l h
    let I := Icc (-(1/8):ℝ) (1/8)
    ContinuousOn F S → (∀ z∈S,|F z|≤O) →
    (∀ x∈I,∀ w∈S,w.1<t → F (t,x)≤F w+(x-w.2)^2/(2*(t-w.1))) →
    (∀ x∈I,∀ T<t,∀ ε>0,∀ z∈Ioo A T ×ˢ Ioo l h,∀ K : ℝ,
      let ψ := fun a b : ℝ => K-((b-x)^2/2+ε)/(t-a)
      (∀ w∈Icc A T ×ˢ Icc l h,ψ w.1 w.2≤F w) → ψ z.1 z.2=F z →
      ∀ V P : ℝ,HasDerivAt (fun a => ψ a z.2) V z.1 → HasDerivAt (ψ z.1) P z.2 → 0≤V+P^2/2) →
    ∀ x∈I,∀ y∈I,|F (t,y)-F (t,x)|≤B*|y-x| := by
  let N := 2*O+1
  have np : 0<N := by dsimp [N]; linarith
  let τ := min (1/2:ℝ) ((1/8:ℝ)^2/(2*N))
  have tp : 0<τ := lt_min (by norm_num) (by positivity)
  refine ⟨2/τ,by positivity,?_⟩
  intro F t late _ A l h S I fc cap dom sup
  let W := {w : ℝ × ℝ | w∈S ∧ w.1<t ∧ (w.1=A ∨ w.2=l ∨ w.2=h)}
  have At' : A<t := by dsimp [A]; linarith
  have el : l= -(1/4:ℝ) := rfl
  have eh : h=(1/4:ℝ) := rfl
  have space (x : ℝ) (hx : x∈I) : x∈Icc l h := ⟨(by norm_num [l] : l≤ -(1/8:ℝ)).trans hx.1,hx.2.trans (by norm_num [h] : (1/8:ℝ)≤h)⟩
  have approach (x : ℝ) (hx : x∈I) (η : ℝ) (ep : 0<η) : ∃ w∈W,F w+(x-w.2)^2/(2*(t-w.1))<F (t,x)+η := by
    by_contra! no
    have q := local_backward_action_boundary F A t l h x (F (t,x)+η) At' (space x hx) fc (by linarith)
      (fun z hz st ed => by rw [show (z.2-x)^2=(x-z.2)^2 by ring]; exact no z ⟨hz,st,ed⟩)
    obtain ⟨T,Tt,rest⟩ := q
    obtain ⟨tt,pt,z,hz,K,under,touch,V,P,dv,dx,neg⟩ := rest
    exact neg.not_ge (sup x hx T tt Tt pt z hz K under touch V P dv dx)
  have geo (x : ℝ) (hx : x∈I) (w : ℝ × ℝ) (hw : w∈W) :
      ((1/2:ℝ)≤t-w.1 ∨ (1/8:ℝ)≤|x-w.2|) ∧ |x-w.2|≤1 := by
    have xl : -(1/8:ℝ)≤x := hx.1
    have xh : x≤(1/8:ℝ) := hx.2
    have left : -(1/4:ℝ)≤w.2 := hw.1.2.1
    have right : w.2≤(1/4:ℝ) := hw.1.2.2
    have d : |x-w.2|≤1 := abs_le.mpr ⟨by linarith only [xl,right],by linarith only [xh,left]⟩
    refine ⟨?_,d⟩
    rcases hw.2.2 with e|e|e
    · left; rw [e]; dsimp [A]; linarith
    · right; rw [e]; exact (show 1/8≤x-l by dsimp [l]; linarith only [xl]).trans (le_abs_self _)
    · right; rw [e]; exact (show 1/8≤ -(x-h) by dsimp [h]; linarith only [xh]).trans (neg_le_abs _)
  have osc (x : ℝ) (hx : x∈I) (w : ℝ × ℝ) (hw : w∈W) : F (t,x)-F w+1≤N := by
    have C := abs_le.mp (cap (t,x) ⟨⟨At'.le,le_rfl⟩,space x hx⟩)
    have D := abs_le.mp (cap w hw.1)
    dsimp [N]; linarith only [C.2,D.1]
  have pay := local_action_space_modulus F W I t (1/2) (1/8) N 1 (by norm_num) (by norm_num) np
    (fun _ hw => hw.2.1) geo osc (fun x hx w hw => dom x hx w hw.1 hw.2.1) approach
  intro x hx y hy
  have d : |y-x|≤1 := abs_le.mpr ⟨by linarith only [hy.1,hx.2],by linarith only [hy.2,hx.1]⟩
  apply (pay x hx y hy).trans
  change (1*|y-x|+|y-x|^2/2)/τ≤(2/τ)*|y-x|
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ tp.le
  nlinarith only [mul_le_mul_of_nonneg_right d (abs_nonneg (y-x)),abs_nonneg (y-x)]
end KS.Stability