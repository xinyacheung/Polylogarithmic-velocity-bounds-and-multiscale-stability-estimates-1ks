import KS.Stability.Localization.InteractionActualBox
import KS.Stability.Localization.InteractionCutoff
import KS.Stability.Localization.InteractionTimeFunding
open Set MeasureTheory SchwartzMap
namespace KS.Stability
/-- Genuine finite band estimate with the supremum still outside the
time history. Only the uniform local square mass and the two actual
space-time payments remain. -/
theorem local_interaction_actual_band :
    ∃ C : ℝ,1≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch x₀ r a b c B : ℝ),
    a≤b → 0<B → (∀ t∈Icc a b,0<epoch+r^4*t) →
    ∀ (I : Finset ℤ) (ℓ : ℤ→ℝ),
    (∀ i∈I,((Real.sqrt 2)^i)^2≤ℓ i ∧ ℓ i≤2*((Real.sqrt 2)^i)^2 ∧ 0<ℓ i ∧ ℓ i≤B) →
    let U := physicalKSNormalizedVelocity φ hφ p epoch x₀ r
    let ψ := fun x => finiteHLEnergyCutoff 0 ((x-c)/B)
    let d := fun t => ∫ x in c-6*B..c+6*B,(deriv (deriv (U t)) x)^2
    let K := fun t => ∫ x in c-2*B..c+2*B,|U t x|^3
    let Q := fun i => (∫ t in a..b,∫ x in c-B..c+B,ψ x*(U t (x+ℓ i)-U t x)^4)/Real.sqrt (ℓ i)
    (∀ t∈Icc a b,(∫ x in c-6*B..c+6*B,(U t x)^2)≤16) →
    (∑ i∈I,(Q i)^2)≤(C*(1+(∫ t in a..b,d t)+(b-a)*((B⁻¹)^4+(r^2)^2)+B⁻¹*(∫ t in a..b,K t)))^2 := by
  obtain ⟨C,c1,cut⟩ := local_interaction_cutoff
  obtain ⟨C₁,C₂,n1,n2,fund⟩ := local_interaction_time_funding
  have nc : 0≤C := zero_le_one.trans c1
  let G := 1+12*(C₁+C₂)*C
  refine ⟨G,by dsimp [G]; nlinarith only [mul_nonneg (add_nonneg n1 n2) nc],?_⟩
  intro φ hφ p epoch x₀ r a b c B ab bp pos I ℓ bands U ψ d K Q mass
  let F := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r 1
  let ψ' := fun x => finiteHLEnergyCutoff 1 ((x-c)/B)/B
  let ψ'' := fun x => finiteHLEnergyCutoff 2 ((x-c)/B)/B^2
  have S : finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r 1=U := by
    funext t x; simp only [U,finiteProtectedHLSlowVelocity,one_mul]
  have hpos (t : ℝ) (ht : t∈Icc a b) : 0<epoch+r^4*(1*t) := by simpa only [one_mul] using pos t ht
  have sm (t : ℝ) (ht : t∈Icc a b) : ContDiff ℝ 4 (U t) := physicalKSNormalizedVelocity_space_smooth φ hφ (pos t ht)
  have ant (t : ℝ) (ht : t∈Icc a b) (x : ℝ) : HasDerivAt (F t) (U t x) x := by
    rw [←S]
    exact hasDerivAt_finiteProtectedHLSlowHeight_space φ hφ zero_lt_one (hpos t ht) x
  have H := cut c B bp
  have hp (x : ℝ) : HasDerivAt ψ (ψ' x) x ∧ HasDerivAt ψ' (ψ'' x) x := H.1 x
  have test (x : ℝ) (hx : x∈Icc (c-B) (c+B)) : |ψ x|≤C ∧ |ψ' x|≤C*B⁻¹ ∧ |ψ'' x|≤C*(B⁻¹)^2 := by
    simpa only [ψ,ψ',ψ'',div_eq_mul_inv,inv_pow] using (H.2.1 x hx).2
  have endl : ψ (c-B)=0 ∧ ψ (c+B)=0 ∧ ψ' (c-B)=0 ∧ ψ' (c+B)=0 := H.2.2.2
  have cψ : Continuous ψ := continuous_iff_continuousAt.mpr (fun x => (hp x).1.continuousAt)
  have cψ' : Continuous ψ' := continuous_iff_continuousAt.mpr (fun x => (hp x).2.continuousAt)
  have coord : Continuous (fun x : ℝ => (x-c)/B) := (continuous_id.sub continuous_const).div_const _
  have cψ'' : Continuous ψ'' := ((finite_HL_energy_cutoff_cont 2).comp coord).div_const _
  have j (n : ℕ) (hn : n≤4) (l h : ℝ) : ContinuousOn (fun z : ℝ×ℝ => iteratedDeriv n (U z.1) z.2) (Icc a b ×ˢ Icc l h) := by
    rw [←S]
    exact finite_HL_joint_slow_jet φ hφ hpos n hn
  have id' : IntervalIntegrable d volume a b := by
    apply local_box_time_integrable ab (by linarith only [bp] : c-6*B≤c+6*B)
    apply ((j 2 (by decide) (c-6*B) (c+6*B)).pow 2).congr
    intro z _
    change (deriv (deriv (U z.1)) z.2)^2=(iteratedDeriv 2 (U z.1) z.2)^2
    simp only [show 2=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero]
  have ik : IntervalIntegrable K volume a b := by
    apply local_box_time_integrable ab (by linarith only [bp] : c-2*B≤c+2*B)
    apply ((j 0 (by decide) (c-2*B) (c+2*B)).abs.pow 3).congr
    intro z _
    change |U z.1 z.2|^3=|iteratedDeriv 0 (U z.1) z.2|^3
    rw [iteratedDeriv_zero]
  have lh : c-B≤c+B := by linarith only [bp]
  have box (i : ℤ) := local_interaction_actual_box φ hφ (p:=p) (x₀:=x₀) zero_lt_one ab lh hpos (ℓ i) ψ ψ' ψ''
    (fun x _ => (hp x).1) (fun x _ => (hp x).2) cψ''.continuousOn endl
  simp only [S,one_pow,inv_one,div_one,localIncrement,intervalIntegral.integral_div] at box
  have scale {q e f d : ℝ} (z : ℝ) (H : q/12=e-f-d) : q/z/12=e/z-f/z-d/z := by
    rw [←sub_div,←sub_div,←H]; ring
  have result := fund U F a b c B (r^2) C ab bp (sq_nonneg _) nc sm ant ψ ψ' ψ'' cψ cψ' cψ'' test I ℓ bands mass id' ik
    (fun i _ => (box i).1.div_const (Real.sqrt (ℓ i))) Q (fun i _ => div_nonneg
      (intervalIntegral.integral_nonneg ab (fun t _ => intervalIntegral.integral_nonneg lh (fun x _ =>
        mul_nonneg (finite_HL_energy_cutoff_nonneg _) (by positivity)))) (Real.sqrt_nonneg _)) (fun i _ => by
        dsimp only [Q]; rw [intervalIntegral.integral_div]
        exact scale (Real.sqrt (ℓ i)) (box i).2)
  let Y := (∫ t in a..b,d t)+(b-a)*((B⁻¹)^4+(r^2)^2)+B⁻¹*(∫ t in a..b,K t)
  have dp : 0≤∫ t in a..b,d t := intervalIntegral.integral_nonneg ab (fun t _ => intervalIntegral.integral_nonneg (by linarith only [bp]) (fun x _ => sq_nonneg _))
  have kp : 0≤∫ t in a..b,K t := intervalIntegral.integral_nonneg ab (fun t _ => intervalIntegral.integral_nonneg (by linarith only [bp]) (fun x _ => pow_nonneg (abs_nonneg _) _))
  have yp : 0≤Y := add_nonneg (add_nonneg dp (mul_nonneg (sub_nonneg.mpr ab) (by positivity))) (mul_nonneg (inv_nonneg.mpr bp.le) kp)
  change _≤(12*(C₁*C+C₂*C*Y))^2 at result
  have eq : 1+(∫ t in a..b,d t)+(b-a)*((B⁻¹)^4+(r^2)^2)+B⁻¹*(∫ t in a..b,K t)=1+Y := by dsimp [Y]; ring
  rw [eq]; apply result.trans; apply pow_le_pow_left₀ (by positivity)
  dsimp only [G]; nlinarith only [mul_nonneg (mul_nonneg n1 nc) yp,mul_nonneg n2 nc,yp]
end KS.Stability
