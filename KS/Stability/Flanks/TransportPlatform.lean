import KS.Stability.Flanks.PairSamplePrice
import KS.Stability.Flanks.TransportBox
import KS.Stability.Flanks.TransportWindowPower
open Set MeasureTheory Filter SchwartzMap
namespace KS.Stability

/-- At every active interior slice the transport term is bounded
directly by the original pair of finite-window platform integrals. -/
theorem macro_flank_transport_platform {D Z : ℝ} (dp : 0≤D) (zp : 0≤Z)
    (cap : ∀ y,|(unitFlankKernel y).re|≤D) :
    ∃ P : ℝ,0≤P ∧ ∀ᶠ V : ℝ in atTop,∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {t z ξ k h speed p epoch c d l r mL mR : ℝ},0<t → 0<h → 1≤h*V → 0<k →
    V^(1-1/1000000:ℝ)/32≤k^3 →
    let rad:=h*V*V^(1/12000:ℝ)
    let o:=p*(t-epoch)
    let lab:=z+o
    ∀ rp : 0<rad,40*h*V≤rad → |ξ-lab|≤rad/2 → c≤d → l≤r → |speed-p|≤V →
    Icc (z-3*rad) (z+3*rad)⊆Icc c d →
    ∀ Φ : ℝ→ℝ,Continuous Φ → (∀ y,|Φ y|≤Z) →
    (∀ x,0≤x → |Φ x+1|≤6*Real.exp (-(1/3:ℝ)*x) ∧ |Φ (-x)-1|≤6*Real.exp (-(1/3:ℝ)*x)) →
    let ψ:=macroFlankShapeCutoff rad lab
    let χ:=fun x=>(ψ x)^2
    let η:=deepWingAsymmetricCutoff (8*h*V) (3*rad/5)
    let m:=physicalTwoFlankCenter φ hφ rad rp t lab
    let U:=physicalKSHeightSlope φ hφ t
    let S:=fun x=>m+k^3*Φ (k*(x-ξ))
    let v:=physicalKSGalileanVelocity φ hφ p epoch t
    let Q:=(∫ x in c..d,η (-(x-z))*(v x-mL)^2)+(∫ x in c..d,η (x-z)*(v x-mR)^2)
    physicalTwoFlankHalfJump φ hφ rad rp t lab=k^3 → (∀ x,|x-lab|≤2*rad → |U x-p|≤V) →
    (∫ x in l..r,deriv χ x*(U x-S x)^2*((S x-speed)/2+(U x-S x)/3))≤
      P*(V/rad)*(Q+(12*36^2)*rad*(V^(1-1/24000:ℝ))^2) := by
  obtain ⟨B,bp,box⟩:=macro_flank_transport_box
  let P:=B*(2*(2+Z))*(2+12*D)
  refine ⟨P,by dsimp only [P];positivity,?_⟩
  filter_upwards [macro_flank_active_shell_power,eventually_ge_atTop (1:ℝ)] with V act V1
  intro φ hφ t z ξ k h speed p epoch c d l r mL mR tp hp hV kp high rad o lab rp wide near cd lr drift guard Φ cf wave tail ψ χ η m U S v Q jump bound
  have vp:=zero_lt_one.trans_le V1
  obtain ⟨_,ab,_⟩:=macro_flank_physical_center_caps (φ:=φ) (hφ:=hφ) tp rp bound
  have kV := (le_abs_self _).trans ab
  rw [jump] at kV
  have truePrice:=box (φ:=φ) (hφ:=hφ) tp rp hp vp wide kp kV near lr drift zp Φ cf wave tail jump bound
  have transfer:=macro_flank_pair_sample_price (φ:=φ) (hφ:=hφ) tp rp hp vp wide dp cap p epoch z mL mR c d cd guard
  have ta:=act kp high hV
  change 36*V/(k*rad)≤36*V^(1-1/24000:ℝ) at ta
  let rest:=12*rad*(36*V^(1-1/24000:ℝ))^2
  have rem : (36*V/(k*rad))^2*(12*rad)≤(2+12*D)*rest:=by
    have e:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ta 2) (show 0≤12*rad by positivity)
    have r0 : 0≤rest:=by dsimp [rest];positivity
    dsimp only [rest] at *
    nlinarith only [e,mul_nonneg dp r0,r0]
  have dom:=add_le_add transfer rem
  have fac : 0≤(B*rad⁻¹)*(2*((2+Z)*V)):=by positivity
  apply truePrice.trans ((mul_le_mul_of_nonneg_left dom fac).trans_eq ?_)
  dsimp only [P,Q,v,η,rest,div_eq_mul_inv]
  ring
end KS.Stability
