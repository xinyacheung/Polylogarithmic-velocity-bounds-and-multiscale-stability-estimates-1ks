import KS.Stability.FiniteIntervals.HLTrueFlankAnchors
import KS.Stability.FiniteIntervals.HLReceiverPointData
open Set
namespace KS.Stability

/-- At the coarse marked sample, both the fitted midpoint and the fitted half-jump
are bounded by the current parent amplitude, with no bound from the root. -/
theorem separated_scale_receiver_macro_anchor_cap
    {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {M D α t X Z r : ℝ}
    (p : HLProtectedReceiver φ hφ M D α) (ht : t∈Icc p.start p.finish)
    (hx : |X-p.center t|≤3*p.width) (M1 : 1≤M) (_d0 : 0≤D) (rp : 0<r)
    (mark : |Z-X|≤M^D*M) (rr : r≤M^D*M) :
    |physicalTwoFlankCenter φ hφ r rp t Z-p.layer.speed|+
      |physicalTwoFlankHalfJump φ hφ r rp t Z|≤M := by
  have vp:=zero_lt_one.trans_le M1
  have A0:=mul_nonneg (Real.rpow_nonneg vp.le D) vp.le
  have w0 : 0≤p.width:=by linarith only [hx,abs_nonneg (X-p.center t)]
  have past:=p.foot t ht X (by linarith only [hx,w0,A0])
  have tp : 0<t:=past.2.1.trans_le (sub_le_self _ (by positivity))
  obtain ⟨x,hx',y,hy',xval,yval⟩:=finite_HL_true_flank_anchors φ hφ tp rp Z
  have raw (z:ℝ) (hz:|z-Z|≤2*r): |physicalKSHeightSlope φ hφ t z-p.layer.speed|≤M:=by
    have H:=p.foot t ht z (by
      linarith only [abs_sub_le z Z (p.center t),abs_sub_le Z X (p.center t),hz,mark,hx,rr,w0,A0])
    simpa only [mul_zero,add_zero] using H.2.2 0 (by constructor <;> norm_num) 0 (by constructor <;> norm_num)
  have L:=raw x (abs_le.mpr ⟨by linarith only [hx'.1],by linarith only [hx'.2,rp]⟩)
  have R:=raw y (abs_le.mpr ⟨by linarith only [hy'.1,rp],by linarith only [hy'.2]⟩)
  rw [xval] at L
  rw [yval] at R
  obtain ⟨l₁,l₂⟩:=abs_le.mp L
  obtain ⟨r₁,r₂⟩:=abs_le.mp R
  rcases le_or_gt 0 (physicalTwoFlankCenter φ hφ r rp t Z-p.layer.speed) with u|u <;>
    rcases le_or_gt 0 (physicalTwoFlankHalfJump φ hφ r rp t Z) with v|v <;>
    simp_all only [abs_of_nonneg,abs_of_nonpos,le_of_lt] <;> linarith only [l₁,l₂,r₁,r₂]

end KS.Stability

