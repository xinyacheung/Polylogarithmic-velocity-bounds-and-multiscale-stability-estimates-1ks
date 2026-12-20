import KS.Stability.Reverse.JointLocalEnvelopeReceiver
open Set
namespace KS.Stability

/-- On an isolated wing, the split of the two extreme minimizing speeds
at one receiver bounds the entire depth of a physical chord. -/
theorem reverse_joint_local_wing_depth (H : ℝ→ℝ)
    {a b h L x p K : ℝ} (ab : a≤b) (hp : 0<h) (lp : 0<L) (kp : 0≤K)
    (lip : ∀ y∈Icc a b,∀ z∈Icc a b, |H y-H z|≤L*|y-z|)
    (hx : x∈Ioo (a+4*h*L) (b-4*h*L))
    (support : ∀ z∈Icc a b,twoFootEnvelopeIn H h a b x+p*(z-x)-(z-x)^2/(2*h)≤H z)
    (split : ∀ l∈Icc a b,∀ r∈Icc a b,
      (∀ z∈Icc a b,shallowForesightAction H h (x+h*p) l≤shallowForesightAction H h (x+h*p) z) →
      (∀ z∈Icc a b,shallowForesightAction H h (x+h*p) r≤shallowForesightAction H h (x+h*p) z) →
      |((x+h*p)-l)/h-((x+h*p)-r)/h|≤K) :
    |H x-twoFootEnvelopeIn H h a b x|≤L*h*K := by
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
    obtain ⟨lm,rm,_⟩ := reverse_joint_local_envelope_feet H hp yl yr w0 w1 bar att support
    have speed := (abs_le.mp (split l yl r yr lm rm)).2
    rw [←sub_div] at speed
    have span := (div_le_iff₀ hp).mp speed
    have left := (abs_le.mp (lip x ix l yl)).2
    have right := (abs_le.mp (lip x ix r yr)).2
    rw [abs_of_pos (sub_pos.mpr hl)] at left
    rw [abs_of_neg (sub_neg.mpr hr)] at right
    have boundl : H x-H l≤L*(h*K) := by
      exact left.trans (mul_le_mul_of_nonneg_left (by linarith only [span,hr]) lp.le)
    have boundr : H x-H r≤L*(h*K) := by
      exact right.trans (mul_le_mul_of_nonneg_left (by linarith only [span,hl]) lp.le)
    have nn : 0≤((1-w)*(l-x)^2+w*(r-x)^2)/(2*h) :=
      div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr w1.le) (sq_nonneg _))
        (mul_nonneg w0.le (sq_nonneg _))) (by positivity)
    have nonneg : 0≤H x-twoFootEnvelopeIn H h a b x := by rw [e,←same x ix]; exact sub_nonneg.mpr le
    rw [abs_of_nonneg nonneg,←att]
    dsimp only [twoFootAction]
    nlinarith only [nn,mul_le_mul_of_nonneg_left boundl (sub_nonneg.mpr w1.le),
      mul_le_mul_of_nonneg_left boundr w0.le]
  · rw [e,contact,same x ix,sub_self,abs_zero]
    positivity

end KS.Stability
