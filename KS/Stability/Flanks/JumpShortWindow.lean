import KS.Stability.DeepWings.ActualAsymmetricWingCutoff
import KS.Stability.Flanks.JumpShortSource
import KS.Stability.Flanks.ScheduledVariancePrice
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

def MacroFlankPlatformRegular {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ}
    (j:PhysicalFiniteHeightLayer φ hφ) (Y m:ℝ→ℝ) (s l u V h rad sign:ℝ) : Prop :=
  (∀ τ∈Icc (s+l) (s+u), |m τ|≤V) ∧ ∀ ab:s+l≤s+u,
    IntervalIntegrable (fun τ=>∫ x in (j.u+9*h*V)..(j.v-9*h*V),
      deepWingAsymmetricCutoff (8*h*V) (3*rad/5)
        (sign*(x-Y ((projIcc (s+l) (s+u) ab τ)-s)))*
        (physicalKSGalileanVelocity φ hφ j.speed j.epoch τ x-m τ)^2) volume (s+l) (s+u)

def MacroFlankWindowVariance {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ}
    (j:PhysicalFiniteHeightLayer φ hφ) (Y:ℝ→ℝ) (s l u V h T rad B:ℝ) (lu:l≤u) : Prop :=
  let a:=s+l;let b:=s+u
  let ab:a≤b:=add_le_add_right lu s
  let z:=fun t=>Y (t-s)
  let Z:=fun t=>z (projIcc a b ab t)
  let vel:=physicalKSGalileanVelocity φ hφ j.speed j.epoch
  let H:=physicalKSGalileanHeight φ hφ j.speed j.epoch
  ∀ sign:ℝ,|sign|=1 → ∃ m:ℝ→ℝ,Measurable m ∧
    (∀ τ∈Icc a b,m τ=deriv (twoFootEnvelopeIn (H τ) h j.u j.v) (z τ+sign*rad)) ∧
    MacroFlankPlatformRegular j Y m s l u V h rad sign ∧
    (∫ τ in a..b,∫ x in (j.u+9*h*V)..(j.v-9*h*V),
      deepWingAsymmetricCutoff (8*h*V) (3*rad/5) (sign*(x-Z τ))*(vel τ x-m τ)^2)
      ≤B*T*rad*V^(2-2/24000:ℝ)

theorem macro_flank_short_window_scales :
    ∀ᶠ V:ℝ in atTop,
    let h:=(V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)
    let rad:=h*V*V^(1/12000:ℝ)
    1≤h*V ∧ 40*h*V≤rad := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/12000)).eventually (eventually_ge_atTop (40:ℝ))] with V v1 big
  intro h rad
  have vp:=zero_lt_one.trans_le v1
  have id:h*V=V^(5/12:ℝ):=by
    dsimp only [h]
    rw [←Real.rpow_mul_natCast vp.le,←Real.rpow_add vp]
    conv_lhs => rhs;rw [←Real.rpow_one V]
    rw [←Real.rpow_add vp];norm_num
  have one:1≤h*V:=id ▸ Real.one_le_rpow v1 (by norm_num)
  refine ⟨one,?_⟩
  have G:=mul_le_mul_of_nonneg_left big (zero_le_one.trans one)
  dsimp only [rad];linarith only [G]

theorem macro_flank_short_window_data {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ}
    {j k:PhysicalFiniteHeightLayer φ hφ} {s t V h K E T rad L R l u:ℝ}
    (base:MacroFlankShortSource j k s t h V E K) (hp:0<h) (tp:0<T)
    (ht:s+2*T=t) (start:T≤l) (_lu:l≤u) (stop:u≤2*T) (Y:ℝ→ℝ)
    (lip:∀ a∈Icc 0 (2*T),∀ b∈Icc 0 (2*T),|Y a-Y b|≤V*|a-b|)
    (real:∀ q∈Icc l u,
      (j.u+(5*h+q)*V<L-V*q ∧ R+V*q<j.v-(5*h+q)*V) ∧
      (L≤Y q-4*rad-2*h*V-V*q ∧ Y q+4*rad+2*h*V+V*q≤R) ∧
      MacroFlankRealWingOscillation j (s+q) (Y q) V h rad) :
    let a:=s+l;let b:=s+u;let z:=fun τ=>Y (τ-s)
    k.a<a ∧ b≤k.b ∧ s≤a ∧ LipschitzOnWith k.L z (Icc a b) ∧
    (∀ τ∈Icc a b,
      k.u+(5*k.age+(τ-s))*k.L<L-k.L*(τ-s) ∧ R+k.L*(τ-s)<k.v-(5*k.age+(τ-s))*k.L ∧
      L≤z τ-4*rad-2*k.age*k.L-k.L*(τ-s) ∧ z τ+4*rad+2*k.age*k.L+k.L*(τ-s)≤R) ∧
    (∀ τ∈Icc a b,MacroFlankRealWingOscillation k τ (z τ) k.L k.age rad) ∧
    (∀ τ∈Icc a b,∀ y∈Icc k.u k.v,|physicalKSGalileanVelocity φ hφ k.speed k.epoch τ y|≤k.L) ∧
    ∀ τ∈Icc a b,let H:=physicalKSGalileanHeight φ hφ k.speed k.epoch τ
      ∀ y∈Ioo (k.u+4*k.age*(k.L:ℝ)) (k.v-4*k.age*(k.L:ℝ)),
      (∃ w,∀ x∈Icc k.u k.v,H y+w*(x-y)-(x-y)^2/(2*k.age)≤H x) → |k.ownLinearError (τ,y)|≤E := by
  intro a b z
  have tr {τ} (hτ:τ∈Icc a b):τ-s∈Icc l u:=⟨by dsimp only [a] at hτ;linarith [hτ.1],by dsimp only [b] at hτ;linarith [hτ.2]⟩
  have full {q:ℝ}(hq:q∈Icc l u):q∈Icc 0 (2*T):=⟨tp.le.trans (start.trans hq.1),hq.2.trans stop⟩
  have lo:k.a<a:=by rw [base.first];dsimp only [a];linarith
  have hi:b≤k.b:=by rw [base.last,←ht];dsimp only [b];linarith
  have past:s≤a:=by dsimp only [a];linarith
  refine ⟨lo,hi,past,?_,?_,?_,?_,?_⟩
  · apply LipschitzOnWith.of_dist_le_mul;intro τ hτ υ hυ
    change |Y (τ-s)-Y (υ-s)|≤(k.L:ℝ)*|τ-υ|
    rw [base.amplitude]
    simpa only [sub_sub_sub_cancel_right] using lip _ (full (tr hτ)) _ (full (tr hυ))
  · intro τ hτ
    obtain ⟨X,Y,_⟩:=real (τ-s) (tr hτ)
    simpa only [base.lower,base.upper,base.age,base.amplitude,z] using And.intro X.1 (And.intro X.2 Y)
  · intro τ hτ
    have H:=(real (τ-s) (tr hτ)).2.2
    simpa only [MacroFlankRealWingOscillation,base.lower,base.upper,base.speed,base.epoch,base.amplitude,base.age,z,add_sub_cancel] using H
  · intro τ hτ y hy
    rw [base.amplitude]
    exact base.cap τ ⟨lo.le.trans hτ.1,hτ.2.trans hi⟩ y hy
  · intro τ hτ H y hy hw
    rw [base.age,base.amplitude] at hy
    rw [base.age] at hw
    exact base.contact τ ⟨past.trans hτ.1,(hτ.2.trans hi).trans_eq base.last⟩ y hy hw

end KS.Stability
