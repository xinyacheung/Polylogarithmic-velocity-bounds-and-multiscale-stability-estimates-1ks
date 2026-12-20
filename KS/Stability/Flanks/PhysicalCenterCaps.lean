import KS.Stability.Reverse.JointActualSampleHeight
open Set MeasureTheory SchwartzMap
namespace KS.Stability

/-- Both sampled endpoints, their center and their signed half jump
are controlled by the original moving-frame velocity on the support. -/
theorem macro_flank_physical_center_caps {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {t rad lab p V : ℝ} (tp : 0<t) (rp : 0<rad) :
    let U:=physicalKSHeightSlope φ hφ t
    let m:=physicalTwoFlankCenter φ hφ rad rp t lab
    let A:=physicalTwoFlankHalfJump φ hφ rad rp t lab
    (∀ x,|x-lab|≤2*rad → |U x-p|≤V) →
    |m-p|≤V ∧ |A|≤V ∧ ∀ x,|x-lab|≤2*rad → |U x-m|≤2*V := by
  intro U m A bounded
  let SL:=physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel rad rp.ne') lab) t
  let SR:=physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel (-rad) (neg_ne_zero.mpr rp.ne')) lab) t
  have mid : m=(SL+SR)/2:=rfl
  have jump : A=(SL-SR)/2:=rfl
  have less (x : ℝ) {r : ℝ} (er : |r|=rad) (ck : r⁻¹*(lab-x)∈Icc (1:ℝ) 2) : |x-lab|≤2*rad:=by
    have rn : r≠0:=fun e=>by rw [e,abs_zero] at er;linarith
    have q:=mul_le_mul_of_nonneg_left (show |r⁻¹*(lab-x)|≤2 from (abs_of_nonneg (zero_le_one.trans ck.1)).trans_le ck.2) (abs_nonneg r)
    rwa [←abs_mul,←mul_assoc,mul_inv_cancel₀ rn,one_mul,er,abs_sub_comm,mul_comm rad] at q
  have SLcap : |SL-p|≤V:=reverse_joint_actual_sample_height φ hφ rp.ne' tp (fun x hx=>bounded x (less x (abs_of_pos rp) hx))
  have SRcap : |SR-p|≤V:=reverse_joint_actual_sample_height φ hφ (neg_ne_zero.mpr rp.ne') tp
    (fun x hx=>bounded x (less x (by rw [abs_neg,abs_of_pos rp]) hx))
  have amax : A≤V:=by linarith only [jump,(abs_le.mp SLcap).2,(abs_le.mp SRcap).1]
  have mcap : |m-p|≤V:=abs_le.mpr ⟨by linarith only [mid,(abs_le.mp SLcap).1,(abs_le.mp SRcap).1],
    by linarith only [mid,(abs_le.mp SLcap).2,(abs_le.mp SRcap).2]⟩
  refine ⟨mcap,abs_le.mpr ⟨?_,amax⟩,?_⟩
  · linarith only [jump,(abs_le.mp SLcap).1,(abs_le.mp SRcap).2]
  · intro x hx
    have H:=abs_sub_le (U x) p m
    rw [abs_sub_comm p m] at H
    linarith only [H,bounded x hx,mcap]
end KS.Stability