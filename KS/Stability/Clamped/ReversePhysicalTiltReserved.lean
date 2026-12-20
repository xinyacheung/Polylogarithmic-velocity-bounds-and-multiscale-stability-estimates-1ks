import KS.Stability.Clamped.ReversePhysicalTiltEnergy
import KS.Stability.Estimates.StrengthenedDaviesGraph
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- The selected age exponent is exactly the same physical observation frame,
not a different tilt after reflection or a frozen-width approximation. -/
theorem reverse_physical_tilt_exponent (κ left width v e o u T r y : ℝ) :
    κ*(left-o+(v-u)*T)+(-κ*(v-u))*r+
      (κ*(width+e*T)+(-κ*e)*r)*y =
      κ*((left+v*(T-r))+(width+e*(T-r))*y-(o+u*(T-r))) := by
  ring
/-- Uniform in the wall dilation, its initial width, and the observation
speed. The nonuniform bounds used to justify integration do not enter the rate. -/
theorem reverse_physical_tilt_reserved {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {left width v e M : ℝ} {f : CellL2}
    (W : ReverseClampedEvolution φ hφ s (affineWall T left v) (affineWall T width e) v e M f)
    (hs : 0<s) (hd : ∀ t,0<affineWall T width e t)
    (o u κ k : ℝ) (hk : 1≤k) (hκ : |κ|≤k)
    (hU : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1, |physicalKSHeightSlope φ hφ (s+t.val)
      (affineWall T left v t+affineWall T width e t*y.val)-u|≤k^3) :
    let A := κ*(left-o+(v-u)*T.val)
    let B := -κ*(v-u)
    let C := κ*(width+e*T.val)
    let D := -κ*e
    let θ := projIcc 0 T.val T.property
    let X := reverseAffineTiltState W A B C D
    let Z := reverseAffineTiltCurvature W A B C D
    let diss := fun r => (affineWall T width e (timeReverse T (θ r)))⁻¹^4*‖Z r‖^2
    ∀ h ∈ Icc 0 T.val,‖X h‖^2+(∫ r in 0..h,diss r+k^4*‖X r‖^2)≤
      ‖Real.exp A • cellExp C f‖^2*Real.exp (129*k^4*h) := by
  intro A B C D θ X Z diss
  have hw (t : TimeInterval T) : C+(-κ*e)*t.val=κ*affineWall T width e (timeReverse T t) := by
    change κ*(width+e*T.val)+(-κ*e)*t.val=κ*(width+e*(T.val-t.val))
    ring
  have he := reverse_physical_tilt_energy W hs hd u κ k A C hk hκ hw hU
  have gd := reverse_affine_tilt_graph_data W hs hd A B C D
  have H := strengthened_davies_graph X diss T.val (128*k^4) (k^4) T.property
    (by positivity) (by positivity) gd.1 ((intervalIntegrable_iff_integrableOn_Ioc_of_le T.property).mpr gd.2.1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le T.property).mpr gd.2.2) (fun r => by dsimp [diss]; positivity)
    (fun t ht h => he 0 t le_rfl ht h)
  have init : X 0=Real.exp A • cellExp C f := by
    have H₀ := (reverse_affine_tilt_factor W A B C D 0).1
    have hz : θ 0=initialTime T := projIcc_of_mem T.property ⟨le_rfl,T.property⟩
    change X 0=Real.exp (A+B*(θ 0).val) • cellExp (C+D*(θ 0).val) (W.agePath (θ 0)) at H₀
    rw [hz] at H₀
    simpa only [initialTime,mul_zero,add_zero,W.terminal] using H₀
  intro h hh
  have z := H h hh
  rw [init,show 128*k^4+k^4=129*k^4 by ring] at z
  exact z
end KS.Stability