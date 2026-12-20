import KS.Stability.Flanks.ChartObjectiveTime
import KS.Stability.SeparatedScales.ReceiverClockBox
open Set MeasureTheory Filter SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability.MacroFlankGateChart

theorem lab_lipschitz {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {j : PhysicalFiniteHeightLayer φ hφ} (w : MacroFlankGateChart j) (vp : 0≤w.V)
    (lip : LipschitzOnWith ⟨w.V,vp⟩ (fun t=>w.Y (t-w.s)) (Icc w.start w.stop)) :
    LipschitzOnWith ⟨w.V+|j.speed|,add_nonneg vp (abs_nonneg _)⟩ w.lab (Icc w.start w.stop) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht u hu
  have H:=lip.dist_le_mul t ht u hu
  change |w.Y (t-w.s)-w.Y (u-w.s)|≤w.V*|t-u| at H
  change |w.Y (t-w.s)+j.speed*(t-j.epoch)-(w.Y (u-w.s)+j.speed*(u-j.epoch))|≤(w.V+|j.speed|)*|t-u|
  rw [show w.Y (t-w.s)+j.speed*(t-j.epoch)-(w.Y (u-w.s)+j.speed*(u-j.epoch))=
    (w.Y (t-w.s)-w.Y (u-w.s))+j.speed*(t-u) by ring]
  have h₁:=abs_add_le (w.Y (t-w.s)-w.Y (u-w.s)) (j.speed*(t-u))
  rw [abs_mul] at h₁;linarith only [H,h₁]

theorem fixed_box_fields {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {j : PhysicalFiniteHeightLayer φ hφ} (w : MacroFlankGateChart j) (lu : w.l≤w.u) (vp : 0≤w.V)
    (lip : LipschitzOnWith ⟨w.V,vp⟩ (fun t=>w.Y (t-w.s)) (Icc w.start w.stop)) :
    ∀ t∈Icc w.start w.stop,let ψ:=macroFlankShapeCutoff w.rad (w.lab t)
    w.pre<w.lab t-2*w.rad ∧ w.lab t+2*w.rad<w.post ∧ (∀ x∈({w.pre,w.post}:Set ℝ),∀ n : ℕ,iteratedDeriv n ψ x=0) ∧
    ∀ x∉Ioc w.pre w.post,ψ x=0 := by
  have ab : w.start≤w.stop:=by dsimp only [start,stop];linarith
  let z:=fun t=>w.Y (t-w.s)
  have travel (t : ℝ) (ht:t∈Icc w.start w.stop) : |z t-z w.start|≤w.V*(t-w.start):=by
    have H:=lip.dist_le_mul t ht w.start ⟨le_rfl,ab⟩
    change |z t-z w.start|≤w.V*|t-w.start| at H
    rwa [abs_of_nonneg (sub_nonneg.mpr ht.1)] at H
  have out (y : ℝ) (hy : 2< |y|) : hLUnitBump y=0:=hLUnitBump.zero_of_le_dist (by change 2≤dist y 0;simpa only [Real.dist_eq,sub_zero] using hy.le)
  intro t ht ψ
  obtain ⟨l,r,ends,_⟩:=separated_scale_receiver_clock_box (drift:=j.speed) (epoch:=j.epoch) w.rp vp z travel hLUnitBump out t ht
  change w.pre<w.lab t-2*w.rad at l
  change w.lab t+2*w.rad<w.post at r
  have eq : (fun x=>hLUnitBump ((x-w.lab t)/w.rad))=ψ:=by
    funext x;dsimp only [ψ,macroFlankShapeCutoff];rw [div_eq_mul_inv,mul_comm]
  change ∀ x∈({w.pre,w.post}:Set ℝ),∀ n : ℕ,iteratedDeriv n (fun x=>hLUnitBump ((x-w.lab t)/w.rad)) x=0 at ends
  rw [eq] at ends
  refine ⟨l,r,ends,?_⟩
  intro x hx
  have far : 2*w.rad< |x-w.lab t|:=lt_of_not_ge (fun H=>hx ⟨by linarith only [l,(abs_le.mp H).1],by linarith only [r,(abs_le.mp H).2]⟩)
  rw [←eq];apply out
  rw [abs_div,abs_of_pos w.rp,lt_div_iff₀ w.rp];exact far
end KS.Stability.MacroFlankGateChart
