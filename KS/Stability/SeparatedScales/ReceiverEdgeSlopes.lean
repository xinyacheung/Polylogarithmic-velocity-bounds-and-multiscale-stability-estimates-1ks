import KS.Stability.SeparatedScales.ReceiverStrongEvent
import KS.Stability.DeepWings.ActualLocalForesightOrder
open Set Filter MeasureTheory
namespace KS.Stability

def receiverMinimizer (H : ℝ→ℝ) (a b h x v : ℝ) : Prop :=
  v∈Icc a b ∧ ∀ z∈Icc a b,shallowForesightAction H h x v≤shallowForesightAction H h x z

def receiverVelocityBracket (H : ℝ→ℝ) (a b h x v : ℝ) : Prop :=
  ∃ l r,receiverMinimizer H a b h x l ∧ receiverMinimizer H a b h x r ∧
    (x-l)/h≤v ∧ v≤(x-r)/h

theorem separated_scale_receiver_bracket (H : ℝ→ℝ→ℝ) (a b h T : ℝ) (Z : ℝ→ℝ)
    (vel : actualFiniteMarkerVelocity H a b h T Z) :
    ∀ᵐ u : ℝ,u∈Icc 0 T → receiverVelocityBracket (H u) a b h (Z u) (deriv Z u) := by
  filter_upwards [vel] with u hu obs
  obtain ⟨l,hl,r,hr,θ,hθ,fl,fr,v⟩:=hu obs
  rcases le_total ((Z u-l)/h) ((Z u-r)/h) with a'|a'
  · refine ⟨l,r,⟨hl,fl⟩,⟨hr,fr⟩,?_,?_⟩
    · nlinarith only [v,mul_le_mul_of_nonneg_left a' (sub_nonneg.mpr hθ.2)]
    · nlinarith only [v,mul_le_mul_of_nonneg_left a' hθ.1]
  · refine ⟨r,l,⟨hr,fr⟩,⟨hl,fl⟩,?_,?_⟩
    · nlinarith only [v,mul_le_mul_of_nonneg_left a' hθ.1]
    · nlinarith only [v,mul_le_mul_of_nonneg_left a' (sub_nonneg.mpr hθ.2)]

def receiverShockSlope (H : ℝ→ℝ) (a b h x v A e : ℝ) : Prop :=
  ∃ l r,receiverMinimizer H a b h x l ∧ receiverMinimizer H a b h x r ∧
    A≤((x-l)/h-(x-r)/h)/2 ∧ |v-((x-l)/h+(x-r)/h)/2|≤e

/-- On a genuine nonzero edge either strong endpoint contracts it.
A lone strong mark has no such distinct edge. -/
theorem separated_scale_receiver_edge_slopes (H H₀ : ℝ→ℝ)
    {a b h L E x y vx vy A e : ℝ} (ab : a≤b) (hp : 0<h) (Lp : 0<L) (Ep : 0<E) (xy : x<y)
    (c : ContinuousOn H (Icc a b)) (c₀ : ContinuousOn H₀ (Icc a b))
    (close : ∀ z∈Icc x y,|finiteProtectedHLValue H a b h z-finiteProtectedHLValue H₀ a b L z|≤E)
    (bx : receiverVelocityBracket H a b h x vx) (by' : receiverVelocityBracket H a b h y vy) :
    let G:=(y-x)/L+6*Real.sqrt (E/h)
    vy-vx≤G ∧ ((receiverShockSlope H a b h x vx A e ∨ receiverShockSlope H a b h y vy A e) →
      vy-vx≤G-A+e) := by
  intro G
  have cmp (i j : ℝ) (hi : receiverMinimizer H a b h x i) (hj : receiverMinimizer H a b h y j) :
      (y-j)/h-(x-i)/h≤G := actual_deep_wing_true_long_short_order_on_segment ab hp Lp Ep xy c c₀ hi.1 hj.1 hi.2 hj.2 close
  obtain ⟨l,r,hl,hr,ll,rr⟩:=bx
  obtain ⟨v,w,hv,hw,vl,wr⟩:=by'
  refine ⟨by linarith only [cmp l w hl hw,ll,wr],?_⟩
  rintro (⟨i,j,hi,hj,gap,speed⟩|⟨i,j,hi,hj,gap,speed⟩)
  · linarith only [cmp j w hj hw,wr,gap,(abs_le.mp speed).1]
  · linarith only [cmp l i hl hi,ll,gap,(abs_le.mp speed).2]

end KS.Stability
