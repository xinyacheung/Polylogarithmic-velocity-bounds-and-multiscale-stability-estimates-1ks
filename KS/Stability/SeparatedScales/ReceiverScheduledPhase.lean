import KS.Stability.SeparatedScales.ReceiverPowers
import KS.Stability.Flanks.ActivePhase
import KS.Stability.Flanks.JumpShortSource
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- The actual scheduled wings of the same coarse label provide the registered
phase in the interior of its true macro time window. The short age belongs
to the constructed short layer, retaining the Galilean frame of the parent. -/
theorem separated_scale_receiver_scheduled_phase {J:ℝ} (J0:0≤J) :
    ∀ᶠ M : ℝ in atTop,let h:=(M^(-(1/3:ℝ)))^4*M^(3/4:ℝ)
    let T:=h*M^(1/6000:ℝ)
    let rad:=h*M*M^(1/12000:ℝ)
    ∀ {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ} {D α:ℝ} (p:HLProtectedReceiver φ hφ M D α),1≤D →
    ∀ {last X:ℝ},last∈Icc p.start p.finish → |X-p.center last|≤3*p.width →
    let j:=p.layer
    let s:=last-2*T
    ∀ (u z:ℝ),u∈Icc T (2*T) → s+u<last →
    j.u+2*j.age*M≤z-4*rad-2*h*M-M*u → z+4*rad+2*h*M+M*u≤j.v-2*j.age*M →
    MacroFlankRealWingOscillation j (s+u) z M h rad →
    ∀ rp:0<rad,M^(1-1/1000000:ℝ)/32≤physicalTwoFlankHalfJump φ hφ rad rp (s+u) (z+j.speed*(s+u-j.epoch)) →
    localizedPhysicalFlankFit φ hφ (s+u) (z+j.speed*(s+u-j.epoch)) rad rp 7 J 36 := by
  obtain ⟨B,hB,short⟩:=macro_flank_common_short_source
  filter_upwards [macro_flank_active_phase (by norm_num : (0:ℝ)≤7) J0 (by norm_num : (0:ℝ)≤36),short,
    separated_scale_receiver_powers,(tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/12000)).eventually (eventually_ge_atTop (40:ℝ))] with M registered cut powers big
  intro h T rad φ hφ D α p d1 last X hlast hx j s u z hu interior left right wings rp jump
  have hm:=powers.1
  have vp:=zero_lt_one.trans_le hm
  have hpos : 0<h:=powers.2.1
  have hsmall : h≤1/16:=powers.2.2.1
  have tp : 0<T:=mul_pos hpos (Real.rpow_pos_of_pos vp _)
  have up : 0<u:=tp.trans_le hu.1
  obtain ⟨k,K,src⟩:=cut d1 p last hlast X hx
  have age1 : 1≤j.age:=by rw [p.age];exact Real.one_le_rpow hm (zero_le_one.trans d1)
  have tk : s+u∈Ioo k.a k.b:=by
    rw [src.first,src.last];change s-h<s+u ∧ s+u<last
    exact ⟨by linarith only [up,hpos],interior⟩
  have hmass : 1≤h*M:=by
    have eq : h=M^(-7/12:ℝ):=by dsimp only [h];rw [←Real.rpow_natCast _ 4,←Real.rpow_mul vp.le,←Real.rpow_add vp];norm_num
    calc 1 ≤ M^(5/12:ℝ):=Real.one_le_rpow hm (by norm_num)
         _ = h*M:=by rw [eq,show (5/12:ℝ)= -7/12+1 by norm_num,Real.rpow_add vp,Real.rpow_one]
  have wide : 40*h*M≤rad:=by have b:=mul_le_mul_of_nonneg_left big (mul_nonneg hpos.le vp.le);dsimp only [rad];nlinarith only [b]
  have hmAge:=mul_le_mul_of_nonneg_right age1 vp.le
  have hmSmall:=mul_le_mul_of_nonneg_right hsmall vp.le
  have room : Icc (z-3*rad) (z+3*rad)⊆Ioo (j.u+4*h*M) (j.v-4*h*M):=by
    intro x hx'
    have v:=mul_pos vp up
    constructor <;> nlinarith only [left,right,hx'.1,hx'.2,hmAge,hmSmall,v,rp,vp]
  have wk : MacroFlankRealWingOscillation k (s+u) z M h rad:=by
    simpa only [MacroFlankRealWingOscillation,src.speed,src.epoch,src.lower,src.upper] using wings
  have goal:=registered k (K:=K) src.amplitude src.positive tk (z:=z)
  simp only [src.age,src.speed,src.epoch,src.lower,src.upper] at goal
  exact goal rp hmass wide room (by simpa only [src.speed,src.epoch,src.lower,src.upper] using src.cap _ (mem_Icc_of_Ioo tk))
    (by simpa only [src.speed,src.epoch,src.lower,src.upper] using src.slope _ tk)
    (by simpa only [src.age] using wk) jump

end KS.Stability

