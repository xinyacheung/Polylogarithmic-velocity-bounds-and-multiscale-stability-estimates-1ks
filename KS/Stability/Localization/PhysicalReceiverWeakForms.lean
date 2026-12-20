import KS.Stability.Localization.HalfReceiverWeakPrice
open Set MeasureTheory SchwartzMap Filter
open scoped NNReal ContDiff Topology
namespace KS.Stability
theorem local_physical_receiver_weak_forms (φ : ℕ → H1) (realφ : ∀ n,star (h1ToL2 (φ n))=h1ToL2 (φ n))
    (p epoch x₀ r L σ : ℕ → ℝ) (a b M A : ℝ) (ab : a≤b) (short : b-a≤1) (hM : 0≤M)
    (lp : ∀ n,0<L n) (hs : ∀ n,0<σ n) (sq : ∀ n,((L n)^3)⁻¹=(σ n)^2)
    (pos : ∀ n t,t∈Icc a b → 0<epoch n+(r n)^4*(L n*t))
    (sn : Tendsto σ atTop (𝓝 0)) (ratio : Tendsto (fun n => ((r n)^2/L n)/σ n) atTop (𝓝 0))
    (K : ℕ → ℝ → ℝ → ℝ) (Kt : ℝ → ℝ → ℝ)
    (cK : ∀ i≤4,ContinuousOn (Function.uncurry (K i)) (Icc a b ×ˢ Icc (-(1/2):ℝ) (1/2)))
    (cKt : ContinuousOn (Function.uncurry Kt) (Icc a b ×ˢ Icc (-(1/2):ℝ) (1/2)))
    (kdx : ∀ i<4,∀ t∈Icc a b,∀ y∈Icc (-(1/2):ℝ) (1/2),HasDerivAt (K i t) (K (i+1) t y) y)
    (kdt : ∀ t∈Icc a b,∀ y∈Icc (-(1/2):ℝ) (1/2),HasDerivAt (fun z => K 0 z y) (Kt t y) t)
    (walls : ∀ i<4,∀ t∈Icc a b,K i t (-(1/2))=0 ∧ K i t (1/2)=0)
    (faces : ∀ y,K 0 b y=0 ∧ K 0 a y=0)
    (test : ∀ t∈Icc a b,∀ y∈Icc (-(1/2):ℝ) (1/2),0≤K 0 t y ∧ K 0 t y≤M ∧ |K 2 t y|≤M ∧ |K 4 t y|≤M) :
    let U := fun n => finiteProtectedHLSlowVelocity (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    (∀ n,(∫ t in a..b,∫ x in (-1:ℝ)..1,(U n t x)^2+((L n)^3)⁻¹*(iteratedDeriv 2 (U n t) x)^2)≤A) →
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (-(1/2):ℝ) (1/2)))
    ∀ w : ℝ × ℝ → ℝ,StronglyMeasurable w → Integrable (fun z => (w z)^4) μ →
      (∀ n,Integrable (fun z => (U n z.1 z.2-w z)^4) μ) →
      Tendsto (fun n => ∫ z,(U n z.1 z.2-w z)^4 ∂μ) atTop (𝓝 0) →
      let G := fun (i : ℕ) (z : ℝ×ℝ) => K 1 z.1 z.2*(w z)^(i+1)/(i+1)+Kt z.1 z.2*(w z)^i/i
      Integrable (G 1) μ → Integrable (G 2) μ →
      (∫ z,G 1 z ∂μ)=0 ∧ 0≤∫ z,G 2 z ∂μ := by
  intro U cap μ w wm wi ei err G g1 g2
  obtain ⟨C,V,X,T,W,F⟩ := local_half_receiver_test_jets a b K Kt cK cKt kdx kdt walls faces
  let S := fun i t y => (1/2:ℝ)^i*K i ((1/2)*t) ((1/2)*y)
  let Y := fun t y => (1/2:ℝ)*Kt ((1/2)*t) ((1/2)*y)
  have bd (t : ℝ) (ht : t∈Icc (2*a) (2*b)) (y : ℝ) (hy : y∈Icc (-1:ℝ) 1) :
      0≤S 0 t y ∧ S 0 t y≤M ∧ |S 2 t y|≤M ∧ |S 4 t y|≤M := by
    have H := test ((1/2)*t) ⟨by linarith only [ht.1],by linarith only [ht.2]⟩ ((1/2)*y) ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
    simp only [S,pow_zero,one_mul,abs_mul]
    refine ⟨H.1,H.2.1,?_,?_⟩
    · norm_num; linarith only [H.2.2.1,hM]
    · norm_num; linarith only [H.2.2.2,hM]
  have H := local_half_receiver_burgers_limit φ realφ p epoch x₀ r L σ a b M A ab short hM lp hs sq pos sn ratio S Y C V X T W F bd cap w wm wi ei err
  have P (i : ℕ) (ig : Integrable (G i) μ) :=
    local_half_receiver_weak_price a b ab w (fun z => K 1 z.1 z.2) (fun z => Kt z.1 z.2) i ig
  have h1 := H.1
  have h2 := H.2
  dsimp only [S,Y,pow_one] at h1 h2
  have e1 := P 1 g1
  have e2 := P 2 g2
  dsimp only at e1 e2
  simp only [pow_one] at h1 h2 e1 e2
  rw [e1] at h1
  rw [e2] at h2
  constructor
  · have eq : 2*(∫ z,G 1 z ∂μ)=0 := by simpa only [G,pow_one] using h1
    linarith only [eq]
  · have ge : 0≤2*(∫ z,G 2 z ∂μ) := by simpa only [G,pow_one] using h2
    linarith only [ge]

end KS.Stability