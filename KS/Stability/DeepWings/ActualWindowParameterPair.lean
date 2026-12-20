import KS.Stability.DeepWings.ActualScheduleSampleRate
import KS.Stability.Flanks.JumpGateWindow

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- The derivative-kernel cap is fixed before the radius and any
physical weak solution enter the parameter calculation. -/
theorem actual_deep_wing_macro_derivative_kernel_cap :
    ∃ Bker : ℝ,0≤Bker ∧ ∀ y,|(schwartzDerivative 1 unitFlankKernel y).re|≤Bker := by
  let f := schwartzDerivative 1 unitFlankKernel
  refine ⟨SchwartzMap.seminorm ℝ 0 0 f,apply_nonneg (SchwartzMap.seminorm ℝ 0 0) f,?_⟩
  intro y
  exact (Complex.abs_re_le_norm (f y)).trans (SchwartzMap.norm_le_seminorm ℝ f y)

/-- On one retained receiver window both original moving samples
use the given platforms from the closed variance theorem.
The same pair appears without reselection in the supplied
time integrals and in the derivative of the sampled center and jump. -/
theorem actual_deep_wing_window_measured_parameter_pair
    {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ} {j k:PhysicalFiniteHeightLayer φ hφ}
    {s t V h K E T rad L R l u Bker:ℝ}
    (base:MacroFlankShortSource j k s t h V E K) (hp:0<h) (tp:0<T)
    (vp:1≤V) (rp:1≤rad) (wide:40*h*V≤rad)
    (ht:s+2*T=t) (start:T≤l) (lu:l≤u) (stop:u≤2*T) (Y:ℝ→ℝ)
    (lip:∀ a∈Icc 0 (2*T),∀ b∈Icc 0 (2*T),|Y a-Y b|≤V*|a-b|)
    (real:∀ q∈Icc l u,
      (j.u+(5*h+q)*V<L-V*q ∧ R+V*q<j.v-(5*h+q)*V) ∧
      (L≤Y q-4*rad-2*h*V-V*q ∧ Y q+4*rad+2*h*V+V*q≤R) ∧
      MacroFlankRealWingOscillation j (s+q) (Y q) V h rad)
    (Bkerp:0≤Bker) (BkerBound:∀ y,|(schwartzDerivative 1 unitFlankKernel y).re|≤Bker) :
    let a:=s+l
    let b:=s+u
    let z:=fun τ=>Y (τ-s)
    let lab:=fun τ=>z τ+j.speed*(τ-j.epoch)
    let rx : 0<rad := zero_lt_one.trans_le rp
    let dN := fun n : ℕ=>∫ y,|(schwartzDerivative n unitFlankKernel y).re|
    let C₀ := 2*((dN 4+dN 5)+(dN 2+dN 3)+(dN 1+dN 2))
    let S₀ := 2*V^(1-1/24000:ℝ)
    let m:=fun τ=>physicalTwoFlankCenter φ hφ rad rx τ (lab τ)
    let A:=fun τ=>physicalTwoFlankHalfJump φ hφ rad rx τ (lab τ)
    let Q:=fun sign (m0:ℝ→ℝ)=>macroFlankGateWing j Y m0 s V h rad sign
    let H:=physicalKSGalileanHeight φ hφ j.speed j.epoch
    ∀ ml mr : ℝ→ℝ,
      (∀ τ∈Icc a b,ml τ=deriv (twoFootEnvelopeIn (H τ) h j.u j.v) (z τ+(-1:ℝ)*rad) ∧
        mr τ=deriv (twoFootEnvelopeIn (H τ) h j.u j.v) (z τ+rad)) →
      (∀ τ∈Icc a b,|ml τ|≤V ∧ |mr τ|≤V) →
      ∀ᵐ τ ∂volume.restrict (Ioc a b),τ∈Ioo a b →
        |deriv m τ|+|deriv A τ|≤2*C₀*V*S₀/rad+Bker/(2*rad^2)*(Q (-1) ml τ+Q 1 mr τ) := by
  intro a b z lab rx dN C₀ S₀ m A Q H ml mr anchors caps
  have ab : a≤b := add_le_add_right lu s
  obtain ⟨lo,hi,past,zL,bounds,osc,speed,source⟩:=
    macro_flank_short_window_data base hp tp ht start lu stop Y lip real
  have ap : 0<a := base.positive.trans lo
  have J1 : 1≤(k.L:ℝ) := base.amplitude.symm ▸ vp
  have wide' : 40*k.age*(k.L:ℝ)≤rad := by rwa [base.age,base.amplitude]
  have P₁ (sign r : ℝ) (side:(r=rad ∧ sign= -1)∨(r= -rad ∧ sign=1))
      (w : ℝ→ℝ) (anchor : ∀ τ∈Icc a b,w τ=deriv (twoFootEnvelopeIn (H τ) h j.u j.v) (z τ+sign*rad))
      (cap : ∀ τ∈Icc a b,|w τ|≤V) :
      ∀ᵐ τ ∂volume.restrict (Ioc a b),τ∈Ioo a b →
        |deriv (fun υ=>physicalKSFlankSample φ hφ
          (centeredLinearizedHeightKernel (physicalFlankKernel r (by
            rcases side with ⟨eq,_⟩|⟨eq,_⟩ <;> rw [eq] <;> linarith only [rx])) (lab υ)) υ) τ|
          ≤C₀*V*S₀/rad+Bker/(2*rad^2)*Q sign w τ := by
    have link (τ : ℝ) (hτ : τ∈Icc a b) :
        w τ=deriv (twoFootEnvelopeIn (physicalKSGalileanHeight φ hφ k.speed k.epoch τ)
          k.age k.u k.v) (z τ+sign*rad) ∧ |w τ|≤(k.L:ℝ) := by
      rw [base.speed,base.epoch,base.age,base.lower,base.upper,base.amplitude]
      exact ⟨anchor τ hτ,cap τ hτ⟩
    have clock := k.wing_actual_scheduled_parameter_rate base.positive J1 ab lo hi past
      wide' rp side Bkerp BkerBound z w zL bounds osc base.slope link speed
    filter_upwards [clock] with τ ct hτ
    have H := ct hτ
    simpa only [base.speed,base.epoch,base.age,base.lower,base.upper,base.amplitude,lab,Q,z,
      macroFlankGateWing,projIcc_of_mem ab (Ioo_subset_Icc_self hτ)] using H
  have mlrate := P₁ (-1) rad (Or.inl ⟨rfl,rfl⟩) ml
    (fun τ hτ=>(anchors τ hτ).1) (fun τ hτ=>(caps τ hτ).1)
  have mrrate := P₁ 1 (-rad) (Or.inr ⟨rfl,rfl⟩) mr
    (fun τ hτ=>by simpa only [one_mul] using (anchors τ hτ).2) (fun τ hτ=>(caps τ hτ).2)
  let K₀ := k.L+‖j.speed‖₊
  have labL : LipschitzOnWith K₀ lab (Icc a b) := by
    have lin : LipschitzWith ‖j.speed‖₊ (fun τ : ℝ=>j.speed*(τ-j.epoch)) :=
      LipschitzWith.of_dist_le_mul (by
        intro x y
        simp only [Real.dist_eq,coe_nnnorm,Real.norm_eq_abs]
        rw [show j.speed*(x-j.epoch)-j.speed*(y-j.epoch)=j.speed*(x-y) by ring,abs_mul])
    exact zL.add lin.lipschitzOnWith
  obtain ⟨M,MB⟩:=isCompact_Icc.exists_bound_of_continuousOn labL.continuousOn
  have Mp : 0≤max M 0 := le_max_right .. 
  have labRange : MapsTo lab (Icc a b) (Icc (-(max M 0)) (max M 0)) := by
    intro x hx
    exact abs_le.mp ((MB x hx).trans (le_max_left ..))
  have sum := actual_deep_wing_two_flank_parameter_flux_ae φ hφ rx ap ab
    (show -(max M 0)≤max M 0 by linarith only [Mp]) lab K₀ labL labRange
    (fun τ=>C₀*V*S₀/rad+Bker/(2*rad^2)*Q (-1) ml τ)
    (fun τ=>C₀*V*S₀/rad+Bker/(2*rad^2)*Q 1 mr τ)
    (by filter_upwards [mlrate,mrrate] with τ hl hr hi; exact ⟨hl hi,hr hi⟩)
  filter_upwards [sum] with τ paid hi
  exact (paid hi).trans_eq (by ring)



end KS.Stability
