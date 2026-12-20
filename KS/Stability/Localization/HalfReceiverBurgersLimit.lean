import KS.Stability.Localization.HalfReceiverCaps
import KS.Stability.Localization.HalfReceiverFourthLimit
import KS.Stability.Localization.StrongPhysicalBurgersLimit
open Set MeasureTheory SchwartzMap Filter
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Standard test rectangle applied to the strong half-receiver. The
half-scale is the very same actual solution with both spacetime variables
dilated by two. All dissipative inputs are supplied on the original
larger receiver; no strong convergence there is a premise. -/
theorem local_half_receiver_burgers_limit (φ : ℕ → H1) (realφ : ∀ n,star (h1ToL2 (φ n))=h1ToL2 (φ n))
    (p epoch x₀ r L σ : ℕ → ℝ) (a b M A : ℝ) (ab : a≤b) (short : b-a≤1) (hM : 0≤M)
    (lp : ∀ n,0<L n) (hs : ∀ n,0<σ n) (sq : ∀ n,((L n)^3)⁻¹=(σ n)^2)
    (pos : ∀ n t,t∈Icc a b → 0<epoch n+(r n)^4*(L n*t))
    (sn : Tendsto σ atTop (𝓝 0)) (ratio : Tendsto (fun n => ((r n)^2/L n)/σ n) atTop (𝓝 0))
    (K : ℕ → ℝ → ℝ → ℝ) (Kt : ℝ → ℝ → ℝ)
    (cK : ∀ i≤4,ContinuousOn (Function.uncurry (K i)) (Icc (2*a) (2*b) ×ˢ Icc (-1:ℝ) 1))
    (cKt : ContinuousOn (Function.uncurry Kt) (Icc (2*a) (2*b) ×ˢ Icc (-1:ℝ) 1))
    (kdx : ∀ i<4,∀ t∈Icc (2*a) (2*b),∀ y∈Icc (-1:ℝ) 1,HasDerivAt (K i t) (K (i+1) t y) y)
    (kdt : ∀ t∈Icc (2*a) (2*b),∀ y∈Icc (-1:ℝ) 1,HasDerivAt (fun z => K 0 z y) (Kt t y) t)
    (walls : ∀ i<4,∀ t∈Icc (2*a) (2*b),K i t (-1)=0 ∧ K i t 1=0)
    (faces : ∀ y,K 0 (2*b) y=0 ∧ K 0 (2*a) y=0)
    (test : ∀ t∈Icc (2*a) (2*b),∀ y∈Icc (-1:ℝ) 1,0≤K 0 t y ∧ K 0 t y≤M ∧ |K 2 t y|≤M ∧ |K 4 t y|≤M) :
    let U := fun n => finiteProtectedHLSlowVelocity (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    (∀ n,(∫ t in a..b,∫ x in (-1:ℝ)..1,(U n t x)^2+((L n)^3)⁻¹*(iteratedDeriv 2 (U n t) x)^2)≤A) →
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (-(1/2):ℝ) (1/2)))
    ∀ w : ℝ × ℝ → ℝ,StronglyMeasurable w → Integrable (fun z => (w z)^4) μ →
      (∀ n,Integrable (fun z => (U n z.1 z.2-w z)^4) μ) →
      Tendsto (fun n => ∫ z,(U n z.1 z.2-w z)^4 ∂μ) atTop (𝓝 0) →
      let v := fun t x => w ((1/2)*t,(1/2)*x)
      let obs := fun (i : ℕ) => ∫ t in 2*a..2*b,∫ y in (-1:ℝ)..1,K 1 t y*(v t y)^(i+1)/(i+1)+Kt t y*(v t y)^i/i
      obs 1=0 ∧ 0≤obs 2 := by
  intro U cap μ w wm wi ei err v obs
  let L' := fun n => L n/2
  let σ' := fun n => Real.sqrt 8*σ n
  have sp : 0<Real.sqrt 8 := by positivity
  have Lp (n : ℕ) : 0<L' n := div_pos (lp n) (by norm_num)
  have Sp (n : ℕ) : 0<σ' n := mul_pos sp (hs n)
  have sq' (n : ℕ) : ((L' n)^3)⁻¹=(σ' n)^2 := by dsimp only [L',σ']; rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤8),←sq]; ring
  have sn' : Tendsto σ' atTop (𝓝 0) := by simpa only [mul_zero] using sn.const_mul (Real.sqrt 8)
  have ratio' : Tendsto (fun n => (r n)^2/L' n/σ' n) atTop (𝓝 0) := by
    have rr := ratio.const_mul (2/Real.sqrt 8)
    simp only [mul_zero] at rr
    exact rr.congr' (Eventually.of_forall fun n => by dsimp only [L',σ']; ring)
  have poss (n : ℕ) (t : ℝ) (ht : t∈Icc (2*a) (2*b)) : 0<epoch n+(r n)^4*(L' n*t) := by
    rw [show L' n*t=L n*((1/2)*t) by dsimp [L']; ring]
    exact pos n _ ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have price (n : ℕ) := local_half_receiver_caps (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n) a b A ab short (lp n) (pos n) (cap n)
  have E := local_half_receiver_fourth_limit a b φ realφ p epoch x₀ r L w ei err
  have W := (local_half_receiver_transfer a b (-(1/2)) (1/2) (fun z => (w z)^4) wi).1
  norm_num only [show 2*(-(1/2):ℝ)= -1 by norm_num,show 2*(1/2:ℝ)=1 by norm_num] at W
  apply local_strong_physical_burgers_limit φ realφ p epoch x₀ r L' σ' (2*a) (2*b) M (4+4*A) (by linarith only [ab]) hM Lp Sp sq' poss sn' ratio'
    K Kt cK cKt kdx kdt walls faces test (fun n => (price n).1) _ v _ W E.1 E.2
  · intro n; rw [←sq']; exact (price n).2
  · exact (wm.comp_measurable ((measurable_const_mul _).prodMap (measurable_const_mul _))).aestronglyMeasurable
end KS.Stability