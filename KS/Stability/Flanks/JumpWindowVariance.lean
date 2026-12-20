import KS.Stability.Flanks.JumpShortWindow
import KS.Stability.DeepWings.ActualScheduledVarianceClosed
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

theorem macro_flank_short_window_variance (B₀:ℝ) (Bp:1≤B₀) :
    ∃ B:ℝ,1≤B ∧ ∀ {V h:ℝ},1≤V → 0<h → 1≤h*V →
    let T:=h*V^(1/6000:ℝ);let rad:=h*V*V^(1/12000:ℝ)
    40*h*V≤rad →
    ∀ {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ} {j k:PhysicalFiniteHeightLayer φ hφ} {s t K L R l u:ℝ},
    MacroFlankShortSource j k s t h V (B₀*V^(2-1/1000:ℝ)) K →
    s+2*T=t → T≤l → ∀ lu:l≤u,u≤2*T → ∀ Y:ℝ→ℝ,
    (∀ a∈Icc 0 (2*T),∀ b∈Icc 0 (2*T),|Y a-Y b|≤V*|a-b|) →
    (∀ q∈Icc l u,
      (j.u+(5*h+q)*V<L-V*q ∧ R+V*q<j.v-(5*h+q)*V) ∧
      (L≤Y q-4*rad-2*h*V-V*q ∧ Y q+4*rad+2*h*V+V*q≤R) ∧
      MacroFlankRealWingOscillation j (s+q) (Y q) V h rad) →
    MacroFlankWindowVariance j Y s l u V h T rad B lu := by
  obtain ⟨B,hB,price⟩:=macro_flank_scheduled_variance_price B₀
  refine ⟨B,hB,?_⟩
  intro V h v1 hp hV T rad wide φ hφ j k s t K L R l u base ht start lu stop Y lip real
  have vp:=zero_lt_one.trans_le v1
  have tp:0<T:=by dsimp only [T];positivity
  let a:=s+l;let b:=s+u
  have ab:a≤b:=by dsimp only [a,b];linarith
  let z:=fun τ=>Y (τ-s)
  obtain ⟨lo,hi,past,zL,bounds,osc,speed,source⟩:=macro_flank_short_window_data base hp tp ht start lu stop Y lip real
  let E:=B₀*V^(2-1/1000:ℝ)
  have ep:0≤E:=mul_nonneg (zero_le_one.trans Bp) (Real.rpow_nonneg vp.le _)
  have jp:0<k.L:=by exact_mod_cast (base.amplitude.symm ▸ vp : 0<(k.L:ℝ))
  have w:40*k.age*(k.L:ℝ)≤rad:=by rwa [base.age,base.amplitude]
  intro sign hs
  obtain ⟨m,mm,anchor,Q⟩:=k.wing_actual_scheduled_variance_closed (a:=a) (b:=b) (s:=s)
    (rad:=rad) (L:=L) (R:=R) (E:=E) (K:=K) base.positive jp ab lo hi past w hs ep z zL
    bounds osc base.slope speed source
  refine ⟨m,mm,?_,?_,?_⟩
  · intro τ hτ
    simpa only [base.speed,base.epoch,base.age,base.lower,base.upper] using (anchor τ hτ).1
  · have mc : ∀ τ∈Icc a b,|m τ|≤V:=by
      intro τ hτ
      simpa only [base.amplitude] using (anchor τ hτ).2
    refine ⟨mc,?_⟩
    intro ab'
    have hh:=bounds a ⟨le_rfl,ab⟩
    simp only [base.age,base.amplitude,base.lower,base.upper] at hh
    have cd:j.u+9*h*V≤j.v-9*h*V:=(actual_deep_wing_short_macro_walls (z:=z a) hp vp
      (show 32*h*V≤rad by nlinarith only [wide,mul_pos hp vp])
      (sub_nonneg.mpr past) hh.1 hh.2.1 hh.2.2.1 hh.2.2.2).1
    let Z:=fun τ=>z (projIcc a b ab τ)
    have zc:Continuous Z:=zL.continuousOn.comp_continuous
      (continuous_subtype_val.comp (continuous_projIcc (h:=ab))) (fun τ=>(projIcc a b ab τ).property)
    let ζ:=fun (τ x:ℝ)=>deepWingAsymmetricCutoff (8*h*V) (3*rad/5) (sign*(x-Z τ))
    have rz:0<rad:=by linarith only [wide,mul_pos hp vp]
    have zeta:Continuous (Function.uncurry ζ):=
      (deepWingAsymmetricCutoff_fields (ρ:=8*h*V) (W:=3*rad/5)
        (by positivity) (by positivity) (by nlinarith only [wide,mul_pos hp vp])).1.continuous.comp
        (continuous_const.mul (continuous_snd.sub (zc.comp continuous_fst)))
    have data:=k.wing_actual_variance_is_integrable base.positive lo.le hi ab cd vp.le m mm mc ζ zeta.continuousOn
    simpa only [base.speed,base.epoch] using data
  · have dur:b-a≤T:=by dsimp only [a,b];linarith
    have pay:=price v1 hp hV ab dur wide
    apply le_trans _ pay
    simpa only [base.speed,base.epoch,base.age,base.amplitude,base.lower,base.upper,E,a,b,z,rad,T] using Q

end KS.Stability
