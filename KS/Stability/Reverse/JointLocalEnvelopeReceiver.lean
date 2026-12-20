import KS.Stability.Reverse.JointLocalEnvelopeFeet
import KS.Stability.FiniteIntervals.EnvelopeSupportBound
import KS.Stability.FiniteIntervals.EnvelopeLocalSlope
open Set
namespace KS.Stability

/-- At every buffered physical point, including contact and open chords,
the restricted-envelope support is between two true finite short-value
foot slopes. The receiver moves by at most h times the same local cap. -/
theorem reverse_joint_local_envelope_receiver (H : ℝ → ℝ)
    {a b h L x p : ℝ} (ab : a≤b) (hp : 0<h) (lp : 0<L)
    (lip : ∀ y∈Icc a b,∀ z∈Icc a b, |H y-H z|≤L*|y-z|)
    (hx : x∈Ioo (a+4*h*L) (b-4*h*L))
    (support : ∀ z∈Icc a b,twoFootEnvelopeIn H h a b x+p*(z-x)-(z-x)^2/(2*h)≤H z) :
    let X := x+h*p
    |X-x|≤h*L ∧ ∃ l∈Icc a b,∃ r∈Icc a b,∃ w∈Icc (0:ℝ) 1,
      (∀ z∈Icc a b,shallowForesightAction H h X l≤shallowForesightAction H h X z) ∧
      (∀ z∈Icc a b,shallowForesightAction H h X r≤shallowForesightAction H h X z) ∧
      p=(1-w)*((X-l)/h)+w*((X-r)/h) := by
  intro X
  have P := finiteTwoFoot_supporting_slope_abs_le ab hp lp lip hx support
  constructor
  · dsimp only [X]; rw [add_sub_cancel_left,abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left P hp.le
  let G := fun z => H (projIcc a b ab z)
  have gc := clipped_height_lipschitz ab lp.le lip
  have e := twoFootEnvelopeIn_eq_clipped_of_buffer hp ab lp.le lip ⟨hx.1.le,hx.2.le⟩
  have pos : 0<4*h*L := by positivity
  have ix : x∈Icc a b := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have same (z : ℝ) (hz : z∈Icc a b) : G z=H z := by dsimp only [G]; rw [projIcc_of_mem ab hz]
  change twoFootEnvelopeIn H h a b x=twoFootEnvelope G h x at e
  have le : twoFootEnvelope G h x≤G x := sub_nonneg.mp (twoFootEnvelope_gap_bound hp gc x).1
  rcases lt_or_eq_of_le le with gap|contact
  · obtain ⟨l,r,hl,hr,A⟩ := twoFootEnvelope_interior_feet hp gc gap
    have length := twoFootEnvelope_strict_chord_span hp gc hl hr gap A
    have yl : l∈Icc a b := ⟨by linarith [hx.1],by linarith [ix.2]⟩
    have yr : r∈Icc a b := ⟨by linarith [ix.1],by linarith [hx.2]⟩
    let w := (x-l)/(r-l)
    have den : 0<r-l := sub_pos.mpr (hl.trans hr)
    have w0 : 0<w := div_pos (sub_pos.mpr hl) den
    have w1 : w<1 := (div_lt_one den).2 (by linarith)
    have bar : x=(1-w)*l+w*r := by dsimp only [w]; field_simp; ring
    have att : twoFootAction H h x l r w=twoFootEnvelopeIn H h a b x := by
      rw [e,A]; dsimp only [twoFootAction,w]; rw [projIcc_of_mem ab yl,projIcc_of_mem ab yr]
    exact ⟨l,yl,r,yr,w,⟨w0.le,w1.le⟩,
      reverse_joint_local_envelope_feet H hp yl yr w0 w1 bar att support⟩
  · have eq := e.trans (contact.trans (same x ix))
    rw [eq] at support
    have foot := reverse_joint_local_envelope_contact H hp support
    refine ⟨x,ix,x,ix,0,⟨le_rfl,zero_le_one⟩,foot,foot,?_⟩
    dsimp only [X]; field_simp; ring

end KS.Stability

