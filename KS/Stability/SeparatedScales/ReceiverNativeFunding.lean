import KS.Stability.SeparatedScales.ReceiverLivePrice
import KS.Stability.Flanks.JumpLiveCurvature
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
local notation "α₀" => (3/10000000000:ℝ)

/-- The physical short-layer inequalities fund the exact coarse paths
requested by the final wall estimate, with constants selected before V. -/
theorem separated_scale_receiver_native_funding {Φ:ℝ→ℝ} {Ct:ℝ} (Fro:RitzModeLedger.FrozenReference Φ Ct) :
    ∃ B₀ B J Bg:ℝ,1≤B₀ ∧ 1≤B ∧ 1≤J ∧ 1≤Bg ∧
    ∀ {Γ f g ν:ℝ},1≤Γ → 0≤f → 0≤g → 0<ν → SeparatedLivePrice Φ B₀ B J Bg f g ν →
    ∃ C₀:ℝ,0≤C₀ ∧ ∃ N:ℝ,∀ {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ} {D:ℝ} {amps:ℕ→ℝ} {n:ℕ},
    1≤D → N≤amps n → ∀ w:JointWallPhysicalReceiverWindow φ hφ amps n D α₀,∀ o,SeparatedFundedLives w Φ Γ C₀ o := by
  classical
  obtain ⟨B₀,B,J,Bg,b0,bp,jp,bgp,family⟩:=Fro.live_curvature_clock
  refine ⟨B₀,B,J,Bg,b0,bp,jp,bgp,?_⟩
  intro Γ f g ν gp fp g0 νp price
  let C:=12288*Γ+1
  let G:=12*(1+4*(C+9))
  have C0:0≤C:=by dsimp only [C];linarith
  have G0:0≤G:=by dsimp only [G];positivity
  let coeff:=macroFlankClockCoefficient G B Bg f g ν
  have coeff0:0≤coeff:=by
    have H:=macroFlankJumpConstant_nonneg
    have K:=macroFlankKernelCap_nonneg
    have bp0:=zero_le_one.trans bp
    have bg0:=zero_le_one.trans bgp
    dsimp only [coeff,macroFlankClockCoefficient];positivity
  obtain ⟨N,share⟩:=eventually_atTop.1 (family C0 fp g0 νp (le_rfl:(0:ℝ)≤0))
  obtain ⟨N',native⟩:=eventually_atTop.1 price
  refine ⟨coeff,coeff0,max N N',?_⟩
  intro φ hφ D amps n d1 high w o
  unfold SeparatedFundedLives
  intro V h T W S s rad step p j H I m Y mp ml mh vel rp
  have hb:w.b∈Icc w.a w.b:=⟨w.ordered,le_rfl⟩
  have last:=w.time (Fin.last n) hb
  have room:=w.space (Fin.last n) w.b hb (w.L w.b) ⟨le_rfl,le_add_of_nonneg_right (w.wide _ hb).le⟩
  have full:=@share V ((le_max_left ..).trans high)
  have pay:=@native V ((le_max_right ..).trans high)
  have expT:((1/2:ℝ)/3000)=1/6000:=by norm_num
  have expR:((1/2:ℝ)/6000)=1/12000:=by norm_num
  simp only [←expT,←expR] at full pay
  obtain ⟨short,K,eq,closed,src,all⟩:=full d1 p w.b last (w.L w.b) room
  subst K
  obtain ⟨F,L,l,r,_,_,_,⟨sides,plat,cmp,_,prices,_⟩,life,cover⟩:=all m mp mh ml Y vel (o+j.speed*j.epoch)
  refine ⟨F,L,l,r,?_,?_,cover⟩
  · intro ξ sel
    apply ((prices rp).2 ξ (fun P z hz=>(sel P z hz).2.2.1) ?_).2.1
    intro P z hz
    obtain ⟨ki,lo,⟨lu,variance⟩,up,real,_⟩:=life P z hz
    exact pay d1 p w.b last (w.L w.b) room short closed src rp _ _ _ (sides P z) lo lu up
      (vel _ ki).2.2.1 (vel _ ki).2.2.2 variance real (plat P z hz) (cmp P z hz) (ξ P z) (sel P z hz)
  · intro P z hz
    obtain ⟨ki,lo,⟨lu,_⟩,up,real,_⟩:=life P z hz
    exact ⟨ki,lo,lu,up,fun q hq=>(real q hq).2⟩

end KS.Stability
