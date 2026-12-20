import KS.Stability.Reverse.JointLocalSixPhysical
import KS.Stability.FiniteIntervals.HLAdaptiveTree
open Set MeasureTheory SchwartzMap
namespace KS.Stability

/-- Sixth-order smoothing directly on the same protected foot used by the
real wall, with the smaller past and space margins of that foot. -/
theorem macro_flank_protected_sixth :
    ∃ B : ℝ,1≤B ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {p t x V : ℝ},
      ProtectedActualFootPast φ hφ p t x V →
      |iteratedDeriv 6 (physicalKSHeightSlope φ hφ t) x|≤B*V^3 := by
  obtain ⟨B,hB,H⟩:=reverse_joint_six_local_jets_galilean_past
  refine ⟨512*B,by linarith only [hB],?_⟩
  intro φ hφ p t x V foot
  let r:=V^(-1/3:ℝ)
  obtain ⟨V1,age,cap⟩:=foot
  have vp:=zero_lt_one.trans_le V1
  have rp : 0<r:=Real.rpow_pos_of_pos vp _
  have r1 : r≤1:=Real.rpow_le_one_of_one_le_of_nonpos V1 (by norm_num)
  have hc : r^3=V⁻¹:=by
    dsimp only [r];rw [←Real.rpow_natCast,←Real.rpow_mul vp.le]
    norm_num [Real.rpow_neg_one]
  have pa : 0<t-6*(r/2)^4:=by change 0<t-4*r^4 at age;nlinarith only [age,pow_nonneg rp.le 4]
  have small : (r/2)^2≤1:=by nlinarith only [mul_le_mul r1 r1 rp.le zero_le_one]
  have h:=H φ hφ p t x (r/2) (by positivity) small pa (by
    intro u hu z hz
    have old:=cap (u/16) ⟨by linarith only [hu.1],by linarith only [hu.2]⟩ (z/2)
      ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
    change |physicalKSHeightSlope φ hφ (t+r^4*(u/16)) (x+r*(z/2)+p*(r^4*(u/16)))-p|≤V at old
    rw [show (r/2)^4*u=r^4*(u/16) by ring,show (r/2)*z=r*(z/2) by ring]
    apply (mul_le_mul_of_nonneg_left old (by positivity : 0≤(r/2)^3)).trans
    rw [div_pow,hc];field_simp;linarith only [vp]) 6 (by constructor <;> decide)
  change |iteratedDeriv 6 (physicalKSHeightSlope φ hφ t) x|≤B/(r/2)^9 at h
  have inv : r^9=(V⁻¹)^3:=by rw [←hc];ring
  exact h.trans_eq (by rw [div_pow,inv,inv_pow];field_simp; ring)
end KS.Stability
