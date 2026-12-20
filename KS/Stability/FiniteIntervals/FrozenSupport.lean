import KS.Stability.FiniteIntervals.LocalEnvelopeLock

open Set

namespace KS.Stability

/-- A lower parabola in the actual finite comparison interval bounds
its two-foot action. The estimate uses its actual slope at x. -/
theorem finiteTwoFoot_ge_lower_parabola {H : ℝ → ℝ} {a b h x A p : ℝ}
    (hx : x ∈ Icc a b)
    (hLower : ∀ y ∈ Icc a b, A+p*(y-x)-(y-x)^2/(2*h) ≤ H y) :
    A ≤ twoFootEnvelopeIn H h a b x := by
  have hSelf : H x ∈ twoFootActionsIn H h a b x := by
    exact ⟨x,x,0,hx.1,le_rfl,le_rfl,hx.2,le_rfl,zero_le_one,by ring,by simp [twoFootAction]⟩
  apply le_csInf ⟨H x,hSelf⟩
  rintro _ ⟨l,r,w,hl₀,hl,hr,hr₀,hw₀,hw₁,hbar,rfl⟩
  have hL := mul_le_mul_of_nonneg_left (hLower l ⟨hl₀,hl.trans hx.2⟩) (sub_nonneg.mpr hw₁)
  have hR := mul_le_mul_of_nonneg_left (hLower r ⟨hx.1.trans hr,hr₀⟩) hw₀
  have hSum := add_le_add hL hR
  calc
    A = (1-w)*(A+p*(l-x)) + w*(A+p*(r-x)) := by nlinarith only [congrArg (fun z : ℝ => p*z) hbar]
    _ = ((1-w)*(A+p*(l-x)-(l-x)^2/(2*h))+w*(A+p*(r-x)-(r-x)^2/(2*h)))+
        ((1-w)*(l-x)^2+w*(r-x)^2)/(2*h) := by ring
    _ ≤ (1-w)*H l+w*H r+((1-w)*(l-x)^2+w*(r-x)^2)/(2*h) :=
      add_le_add hSum le_rfl
    _ = twoFootAction H h x l r w := rfl

/-- A true shallow support survives on the finite earlier box. Its
slope shifts by the exact parabola displacement, and its deficit is
charged only the local height time increment and spatial modulus. -/
theorem finiteTwoFoot_frozen_shallow_support {H : ℝ → ℝ → ℝ}
    {a b u v h x₀ p D K L : ℝ} (hh : 0 < h) (_hab : a ≤ b) (_h₀ : x₀ ∈ Icc u v)
    (hSupport : ∀ y ∈ Icc u v,
      H b x₀-D+p*(y-x₀)-(y-x₀)^2/(2*h) ≤ H b y)
    (hTime : ∀ t ∈ Icc a b, ∀ y ∈ Icc u v, |H t y-H b y| ≤ K*(b-t))
    (hSpace : ∀ y ∈ Icc u v, |H b y-H b x₀| ≤ L*|y-x₀|) :
    ∀ t ∈ Icc a b, ∀ x ∈ Icc u v, ∃ E ≥ 0,
      E ≤ D+2*K*(b-t)+(L+|p|)*|x-x₀|+(x-x₀)^2/(2*h) ∧
      (∀ y ∈ Icc u v, H t x-E+(p-(x-x₀)/h)*(y-x)-(y-x)^2/(2*h) ≤ H t y) ∧
      H t x-twoFootEnvelopeIn (H t) h u v x ≤ E := by
  intro t ht x hx
  let Q := fun y => H b x₀-D+p*(y-x₀)-(y-x₀)^2/(2*h)-K*(b-t)
  let E := H t x-Q x
  have hQ (y : ℝ) (hy : y ∈ Icc u v) : Q y ≤ H t y := by
    have H := (neg_le_abs (H t y-H b y)).trans (hTime t ht y hy)
    dsimp [Q]
    linarith only [hSupport y hy,H]
  have hE : 0 ≤ E := sub_nonneg.mpr (hQ x hx)
  have hRec (y : ℝ) :
      H t x-E+(p-(x-x₀)/h)*(y-x)-(y-x)^2/(2*h) = Q y := by
    dsimp [E,Q]
    field_simp [hh.ne']
    ring
  refine ⟨E,hE,?_,fun y hy => (hRec y).trans_le (hQ y hy),?_⟩
  · have Ht := (le_abs_self (H t x-H b x)).trans (hTime t ht x hx)
    have Hs := (le_abs_self (H b x-H b x₀)).trans (hSpace x hx)
    have Hp := neg_le_abs (p*(x-x₀))
    rw [abs_mul] at Hp
    dsimp [E,Q]
    linarith only [Ht,Hs,Hp]
  · have hL := finiteTwoFoot_ge_lower_parabola (h := h) (p := p-(x-x₀)/h) hx
      (fun y hy => (hRec y).trans_le (hQ y hy))
    linarith only [hL]


end KS.Stability
