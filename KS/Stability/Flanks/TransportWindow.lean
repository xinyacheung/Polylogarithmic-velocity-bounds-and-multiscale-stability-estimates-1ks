import KS.Stability.Flanks.TransportPlatform
import KS.Stability.Flanks.GatePlatformInterval
open Set MeasureTheory Filter SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- The measured marker speed and the two scheduled platforms suffice
to integrate the transport charge over the original isolation window.
The majorant also controls the transport on any measurable active set. -/
theorem macro_flank_transport_window {D Z : ℝ} (dp : 0≤D) (zp : 0≤Z)
    (cap : ∀ y,|(unitFlankKernel y).re|≤D) :
    ∃ P : ℝ,0≤P ∧ ∀ᶠ V : ℝ in atTop,∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {a b h T p epoch c d l r W : ℝ},a≤b → 0<a → b-a≤T → 0<h → 1≤h*V → ∀ vp : 0≤V,
    let rad:=h*V*V^(1/12000:ℝ)
    ∀ rp : 0<rad,40*h*V≤rad → c≤d → l≤r → ∀ z ml mr : ℝ→ℝ,LipschitzOnWith ⟨V,vp⟩ z (Icc a b) →
    (∀ t∈Icc a b,Icc (z t-3*rad) (z t+3*rad)⊆Icc c d) →
    ∀ Φ : ℝ→ℝ,Continuous Φ → (∀ y,|Φ y|≤Z) →
    (∀ x,0≤x → |Φ x+1|≤6*Real.exp (-(1/3:ℝ)*x) ∧ |Φ (-x)-1|≤6*Real.exp (-(1/3:ℝ)*x)) →
    let lab:=fun t=>z t+p*(t-epoch)
    let ψ:=fun t=>macroFlankShapeCutoff rad (lab t)
    let χ:=fun t x=>(ψ t x)^2
    let η:=deepWingAsymmetricCutoff (8*h*V) (3*rad/5)
    let m:=fun t=>physicalTwoFlankCenter φ hφ rad rp t (lab t)
    let A:=fun t=>physicalTwoFlankHalfJump φ hφ rad rp t (lab t)
    let U:=physicalKSHeightSlope φ hφ
    let v:=physicalKSGalileanVelocity φ hφ p epoch
    let qL:=fun t=>∫ x in c..d,η (-(x-z t))*(v t x-ml t)^2
    let qR:=fun t=>∫ x in c..d,η (x-z t)*(v t x-mr t)^2
    let core:=(12*36^2)*rad*(V^(1-1/24000:ℝ))^2
    let err:=fun t=>P*(V/rad)*(qL t+qR t+core)
    IntervalIntegrable qL volume a b → IntervalIntegrable qR volume a b →
    (∫ t in a..b,qL t)≤W → (∫ t in a..b,qR t)≤W →
    (∀ t∈Icc a b,∀ x∈Icc c d,|v t x|≤V) →
    IntervalIntegrable err volume a b ∧ (∀ t∈Icc a b,0≤err t) ∧
    (∫ t in a..b,err t)≤P*(V/rad)*(2*W+T*core) ∧
    ∀ᵐ t ∂volume.restrict (Ioc a b),∀ ξ k : ℝ,0<k → V^(1-1/1000000:ℝ)/32≤k^3 →
    A t=k^3 → |ξ-lab t|≤rad/2 →
    let S:=fun x=>m t+k^3*Φ (k*(x-ξ))
    (∫ x in l..r,deriv (χ t) x*(U t x-S x)^2*((S x-deriv lab t)/2+(U t x-S x)/3))≤err t := by
  obtain ⟨P,pp,high⟩:=macro_flank_transport_platform dp zp cap
  refine ⟨P,pp,?_⟩
  filter_upwards [high,eventually_ge_atTop (1:ℝ)] with V pay V1
  intro φ hφ a b h T p epoch c d l r W ab ap len hp hV vp rad rp large cd lr z ml mr lip guard Φ cf wave tail lab ψ χ η m A U v qL qR core err iL iR budL budR vel
  have posV:=zero_lt_one.trans_le V1
  have ep:= (deepWingAsymmetricCutoff_fields (ρ:=8*h*V) (W:=3*rad/5) (by positivity) (by positivity) (by linarith only [large,mul_pos hp posV])).2.1
  have qpos (t:ℝ) : 0≤qL t+qR t:=add_nonneg (intervalIntegral.integral_nonneg cd (fun x _=>mul_nonneg (ep _).1 (sq_nonneg _)))
    (intervalIntegral.integral_nonneg cd (fun x _=>mul_nonneg (ep _).1 (sq_nonneg _)))
  have cp : 0≤core:=by dsimp only [core];positivity
  have fp:=mul_nonneg pp (div_nonneg vp rp.le)
  refine ⟨((iL.add iR).add intervalIntegrable_const).const_mul _,fun t _=>mul_nonneg fp (add_nonneg (qpos t) cp),?_,?_⟩
  · dsimp only [err]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (iL.add iR) intervalIntegrable_const,intervalIntegral.integral_add iL iR,intervalIntegral.integral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (by linarith only [budL,budR,mul_le_mul_of_nonneg_right len cp]) fp
  · have ac:=(show LipschitzOnWith ⟨V,vp⟩ z (uIcc a b) by rwa [uIcc_of_le ab]).absolutelyContinuousOnInterval
    filter_upwards [ae_restrict_of_ae ac.ae_differentiableAt,ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (Measure.ae_ne (volume:Measure ℝ) b)] with t dz ht hb
    have H:=Ioc_subset_Icc_self ht
    have dr:=dz (by rwa [uIcc_of_le ab])
    have speed : |deriv lab t-p|≤V:=by
      have der:=dr.hasDerivAt.add (((hasDerivAt_id t).sub_const epoch).const_mul p)
      change HasDerivAt lab (deriv z t+p*1) t at der
      rw [der.deriv,mul_one,add_sub_cancel_right]
      exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 (lt_of_le_of_ne ht.2 hb)) lip
    have B (x : ℝ) (hx : |x-lab t|≤2*rad) : |U t x-p|≤V:=by
      obtain ⟨ll,uu⟩:=abs_le.mp hx
      dsimp only [lab] at ll uu
      have bd:=vel t H (x-p*(t-epoch)) (guard t H ⟨by linarith only [ll,rp],by linarith only [uu,rp]⟩)
      change |U t (x-p*(t-epoch)+p*(t-epoch))-p|≤V at bd
      rwa [sub_add_cancel] at bd
    intro ξ k kp act jump near S
    exact pay (φ:=φ) (hφ:=hφ) (mL:=ml t) (mR:=mr t) (ap.trans_le H.1) hp hV kp act rp large near cd lr speed (guard t H) Φ cf wave tail jump B
end KS.Stability
