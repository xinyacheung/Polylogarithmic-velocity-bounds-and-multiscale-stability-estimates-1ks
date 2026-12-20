import KS.Stability.DeepWings.ActualShortContactError
import KS.Stability.Reverse.JointLocalShortFootPowers
import KS.Stability.Reverse.JointLocalShortFootSource

open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- Uniform short-age contact source for the real j=3/4 scheduled
macro windows. The constant precedes both the physical solution and
the receiver; the required true past uses the short age itself. -/
theorem actual_deep_wing_scheduled_contact_source :
    ∃ B : ℝ,1≤B ∧ ∀ᶠ V : ℝ in atTop,
    let r := V^(-(1/3:ℝ))
    let h := r^4*V^(3/4:ℝ)
    ∀ {φ : H1} {hφ} (j : PhysicalFiniteHeightLayer φ hφ) {a t : ℝ},
      j.age=h → (j.L:ℝ)=V → a≤t-h → 0<a-4*r^4 →
      (∀ s∈Icc (a-4*r^4) t,∀ z∈Icc (j.u-8*r) (j.v+8*r),
        |physicalKSGalileanVelocity φ hφ j.speed j.epoch s z|≤V) →
      let H := physicalKSGalileanHeight φ hφ j.speed j.epoch t
      ∀ y∈Ioo (j.u+4*h*V) (j.v-4*h*V),
        (∃ w,∀ x∈Icc j.u j.v,H y+w*(x-y)-(x-y)^2/(2*h)≤H x) →
        |j.ownLinearError (t,y)|≤B*V^(2-1/1000:ℝ) := by
  obtain ⟨B,hB,paid⟩:=reverse_joint_local_short_foot_source (κ:=1/2) (j:=3/4)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨B,hB,?_⟩
  filter_upwards [paid, reverse_joint_local_short_foot_powers (κ:=1/2) (j:=3/4)
    (by norm_num) (by norm_num) (by norm_num)] with V pay powers
  intro r h φ hφ j a t age velocity early past cap H y room support
  obtain ⟨V1,me,_,_,_,_,_,_⟩:=powers
  have v : (r^3)⁻¹=V := me
  have P := pay φ hφ j.speed j.epoch a t j.u j.v y early past
    (by rw [v]; exact room)
    (fun s hs z hz=>by rw [v]; exact cap s hs z hz)
    support
  simpa only [PhysicalFiniteHeightLayer.ownLinearError,show (1/2:ℝ)/500=1/1000 by norm_num] using P

end KS.Stability
