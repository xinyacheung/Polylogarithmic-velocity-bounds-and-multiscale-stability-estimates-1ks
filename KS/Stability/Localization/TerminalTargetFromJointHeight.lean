import KS.Stability.Localization.TerminalFromHeightSlope
open Set MeasureTheory SchwartzMap Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace KS.Stability
/-- Uniform target and terminal radius precede the common physical
subsequence. The original bounded-continuous height and its uniform
convergence are consumed on exactly the compactness rectangle. -/
theorem local_terminal_target_from_joint_height (B : ℝ) (bp : 0≤B) :
    ∃ c : ℝ,0<c ∧ c≤1/32 ∧ ∀ d : ℝ,0<d → d<1 →
    let l := 2*(c*d^5)
   
    ∀ (φ : ℕ→H1) (realφ : ∀ n,star (h1ToL2 (φ n))=h1ToL2 (φ n))
      (p epoch x₀ r L : ℕ→ℝ) (a b : ℝ) (ab : a≤b), a≤ -(1/4) → 0≤b →
    (∀ n,0<L n) → (∀ n t,t∈Icc a b → 0<epoch n+(r n)^4*(L n*t)) →
    (∀ᶠ n in atTop,1≤l*L n ∧ ((r n)^2/(l*L n))^2≤4*((l*L n)^3)⁻¹) →
    let U := fun n => finiteProtectedHLSlowVelocity (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    let H := fun n => finiteProtectedHLSlowHeight (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (-(1/2):ℝ) (1/2)))
    let Z := Icc a b × Icc (-(1/2):ℝ) (1/2)
    ∀ (F : Z →ᵇ ℝ) (w : Lp ℝ 4 μ) (g : ℕ→ℝ),
    TendstoUniformly (fun n (z:Z) => H n z.1.val z.2.val-g n) F atTop →
    Tendsto (fun n => ∫ z,(U n z.1 z.2-w z)^4 ∂μ) atTop (𝓝 0) →
    let ext := fun (t x : ℝ) => F (projIcc a b ab t,projIcc (-(1/2):ℝ) (1/2) (by norm_num) x)
    (∀ t∈Icc (-1/4:ℝ) 0,∀ x∈Icc (-1/8:ℝ) (1/8),∀ y∈Icc (-1/8:ℝ) (1/8),|ext t y-ext t x|≤B*|y-x|) →
    ∀ᶠ n in atTop,(∫ x in -(c*d^5)..c*d^5,(U n 0 x)^2)≤d^5 := by
  obtain ⟨C,c1,rule⟩ := local_terminal_from_height_slope
  let K := C*(1+B^4)
  have kp : 0<K := mul_pos (by linarith) (by positivity)
  let c := min (1/32:ℝ) (1/(2*K))
  have cp : 0<c := lt_min (by norm_num) (by positivity)
  have c32 : c≤1/32 := min_le_left ..
  refine ⟨c,cp,by linarith,?_⟩
  intro d dp d1 l
  have d5p := pow_pos dp 5
  have d5s : d^5≤1 := pow_le_one₀ dp.le d1.le
  have lp : 0<l := by dsimp [l]; positivity
  have small : l<1/8 := by dsimp [l]; nlinarith only [c32,mul_le_mul_of_nonneg_left d5s cp.le]
  have le : c≤1/(2*K) := min_le_right ..
  have prod := (le_div_iff₀ (by positivity : 0<2*K)).mp le
  have fee : K*l≤d^5 := by dsimp [l]; nlinarith only [mul_le_mul_of_nonneg_right prod d5p.le]
  intro φ realφ p epoch x₀ r L a b ab low high hL pos fees U H μ Z F w g hc conv ext lip
  have Hlim (t : ℝ) (ht : t∈Icc a b) (x : ℝ) (hx : x∈Icc (-(1/2):ℝ) (1/2)) :
      Tendsto (fun n => H n t x-g n) atTop (𝓝 (ext t x)) := by
    simpa only [ext,projIcc_of_mem ab ht,projIcc_of_mem (by norm_num) hx] using hc.tendsto_at ((⟨t,ht⟩,⟨x,hx⟩):Z)
  have half : l/2=c*d^5 := by dsimp [l]; ring
  have result := (rule B l a b bp lp small (by linarith) high φ realφ p epoch x₀ r L hL pos fees ext w g Hlim conv lip).mono (fun n hn => hn.trans fee)
  simpa only [neg_div,half] using result
end KS.Stability
