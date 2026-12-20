import KS.Stability.Localization.HeightLimitRayUpper
import KS.Stability.Localization.JointHeightVelocityCompactness
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal Topology
namespace KS.Stability
/-- Every space-time chord needed in the late contact comparison is a
genuine physical ray in the original compactness rectangle. -/
theorem local_late_action_from_joint_height (φ : ℕ→H1) (realφ : ∀ n,star (h1ToL2 (φ n))=h1ToL2 (φ n))
    (p epoch x₀ r L : ℕ→ℝ) (M : ℝ) (mp : 0≤M)
    (lp : ∀ n,0<L n) (pos : ∀ n,0<epoch n+(r n)^4*(L n*(-1)))
    (nv : Tendsto (fun n => ((L n)^3)⁻¹) atTop (𝓝 0)) (et : Tendsto (fun n => (r n)^2/L n) atTop (𝓝 0)) :
    let U := fun n => finiteProtectedHLSlowVelocity (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    let H := fun n => finiteProtectedHLSlowHeight (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    ∀ (F : ℝ×ℝ→ℝ) (g : ℕ→ℝ),
    (∀ n t,t∈Icc (-1:ℝ) 0 → (∫ x in (-1:ℝ)..1,(U n t x)^2)≤M) →
    (∀ t∈Icc (-1:ℝ) 0,∀ x∈Icc (-(1/2):ℝ) (1/2),Tendsto (fun n => H n t x-g n) atTop (𝓝 (F (t,x)))) →
    ∀ t∈Icc (-1/4:ℝ) 0,∀ x∈Icc (-1/8:ℝ) (1/8),∀ w∈Icc (-3/4:ℝ) t ×ˢ Icc (-1/4:ℝ) (1/4),w.1<t →
      F (t,x)≤F w+(x-w.2)^2/(2*(t-w.1)) := by
  intro U H F g mass hc t ht x hx w hw earlier
  let v := (x-w.2)/(t-w.1)
  have pd := sub_pos.mpr earlier
  have endpt : w.2+v*(t-w.1)=x := by dsimp [v]; field_simp [pd.ne']; ring
  have spatial : ∀ s∈Icc w.1 t,w.2+v*(s-w.1)∈Icc (-(1/2):ℝ) (1/2) := by
    intro s hs
    by_cases v0 : 0≤v
    · have lo := mul_nonneg v0 (sub_nonneg.mpr hs.1)
      have hi := mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 w.1) v0
      constructor <;> linarith only [lo,hi,endpt,hw.2.1,hx.2]
    · have lo := mul_le_mul_of_nonpos_left (sub_le_sub_right hs.2 w.1) (le_of_not_ge v0)
      have hi := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge v0) (sub_nonneg.mpr hs.1)
      constructor <;> linarith only [lo,hi,endpt,hw.2.2,hx.1]
  have times (s : ℝ) (hs : s∈Icc w.1 t) : s∈Icc (-1:ℝ) 0 := ⟨by linarith only [hw.1.1,hs.1],hs.2.trans ht.2⟩
  have endCon := (hc t (times _ ⟨earlier.le,le_rfl⟩) x (by constructor <;> linarith only [hx.1,hx.2])).sub
    (hc w.1 (times _ ⟨le_rfl,earlier.le⟩) w.2 (by constructor <;> linarith only [hw.2.1,hw.2.2]))
  have result := local_height_limit_ray_upper φ realφ p epoch x₀ r L (-1) w.1 t w.2 v M (F (t,x)-F w) mp lp
    (by linarith only [hw.1.1]) earlier.le pos nv et spatial (fun n s hs => mass n s (times s hs))
    (by simpa only [endpt,sub_sub_sub_cancel_right,Prod.mk.eta] using endCon)
  have price : (t-w.1)*(v^2/2)=(x-w.2)^2/(2*(t-w.1)) := by dsimp [v]; field_simp [pd.ne']
  linarith only [result,price]
end KS.Stability
