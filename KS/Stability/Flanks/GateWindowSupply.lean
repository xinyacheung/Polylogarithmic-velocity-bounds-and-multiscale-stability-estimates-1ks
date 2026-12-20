import KS.Stability.Flanks.GatePlatformPrice
import KS.Stability.Flanks.GatePlatformInterval
import KS.Stability.Flanks.PhysicalCenterCaps
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- A single gate-transition majorant on a real moving marker.
The two inputs Q are the actual scheduled platform integrands, and
the comparator is exactly the lab marker at the same time. -/
theorem macro_flank_gate_window_supply (Φ : ℝ→ℝ) {Z : ℝ} (zp : 0≤Z)
    (cf : Continuous Φ) (wave : ∀ y,|Φ y|≤Z)
    (dint : Integrable (fun y=>|Φ y-(if y≤0 then 1 else -1)|)) :
    ∃ B : ℝ,1≤B ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {a b h T rad V D W : ℝ},a≤b → 0<a → b-a≤T → ∀ rp : 0<rad,0<h → 1≤V →
    1≤h*V → 40*h*V≤rad → 0≤D → (∀ y,|(unitFlankKernel y).re|≤D) →
    ∀ p epoch c d l r : ℝ,c≤d → l≤r → ∀ z mL mR : ℝ→ℝ,
    let o:=fun t=>p*(t-epoch)
    let lab:=fun t=>z t+o t
    let U:=physicalKSHeightSlope φ hφ
    let v:=physicalKSGalileanVelocity φ hφ p epoch
    let m:=fun t=>physicalTwoFlankCenter φ hφ rad rp t (lab t)
    let A:=fun t=>physicalTwoFlankHalfJump φ hφ rad rp t (lab t)
    let ψ:=fun t=>macroFlankShapeCutoff rad (lab t)
    let η:=deepWingAsymmetricCutoff (8*h*V) (3*rad/5)
    let QL:=fun t=>∫ x in c..d,η (-(x-z t))*(v t x-mL t)^2
    let QR:=fun t=>∫ x in c..d,η (x-z t)*(v t x-mR t)^2
    (∀ t∈Icc a b,Icc (z t-3*rad) (z t+3*rad)⊆Icc c d) →
    (∀ t∈Icc a b,∀ x∈Icc c d,|v t x|≤V) →
    IntervalIntegrable QL volume a b → IntervalIntegrable QR volume a b →
    (∫ t in a..b,QL t)≤W → (∫ t in a..b,QR t)≤W →
    let J:=fun t=>B*(h*V)*V^2+(2+12*D)*(QL t+QR t)
    IntervalIntegrable J volume a b ∧ (∀ t∈Icc a b,0≤J t) ∧
    (∫ t in a..b,J t)≤T*B*(h*V)*V^2+(2+12*D)*(2*W) ∧
    ∀ t∈Icc a b,∀ k : ℝ,0<k → A t=k^3 →
    (∫ x in l..r,(ψ t x)^2*(U t x-(m t+k^3*Φ (k*(x-lab t))))^2/2)≤J t := by
  obtain ⟨B,hB,price⟩:=macro_flank_gate_platform_price Φ zp cf wave dint
  refine ⟨B,hB,?_⟩
  intro φ hφ a b h T rad V D W ab ap len rp hp V1 hV wide dp cap p epoch c d l r cd lr z mL mR o lab U v m A ψ η QL QR room vel iL iR budL budR J
  have vp:=zero_lt_one.trans_le V1
  have ηp:=(deepWingAsymmetricCutoff_fields (ρ:=8*h*V) (W:=3*rad/5) (by positivity) (by positivity) (by linarith only [wide,mul_pos hp vp])).2.1
  have pay:=macro_flank_gate_platform_interval ab len vp.le hp.le (zero_le_one.trans hB) (by linarith only [dp] : 0≤2+12*D)
    QL QR iL iR (fun t _=>⟨intervalIntegral.integral_nonneg cd (fun x _=>mul_nonneg (ηp _).1 (sq_nonneg _)),
    intervalIntegral.integral_nonneg cd (fun x _=>mul_nonneg (ηp _).1 (sq_nonneg _))⟩) budL budR
  refine ⟨pay.1,pay.2.1,pay.2.2,?_⟩
  intro t ht k kp jump
  have tp:=ap.trans_le ht.1
  have inner (x : ℝ) (hx : |x-lab t|≤2*rad) : |U t x-p|≤V:=by
    obtain ⟨lo,hi⟩:=abs_le.mp hx
    dsimp only [lab] at lo hi
    have H:=vel t ht (x-o t) (room t ht ⟨by linarith only [lo,rp],by linarith only [hi,rp]⟩)
    change |U t (x-o t+o t)-p|≤V at H
    rwa [sub_add_cancel] at H
  obtain ⟨_,bound,good⟩:=macro_flank_physical_center_caps (φ:=φ) (hφ:=hφ) tp rp inner
  exact price tp rp hp V1 hV wide kp (jump ▸ (le_abs_self (A t)).trans bound) dp cap p epoch (z t) (mL t) (mR t) c d l r cd lr (room t ht) jump good
end KS.Stability
