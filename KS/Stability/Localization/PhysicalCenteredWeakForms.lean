import KS.Stability.Localization.PhysicalReceiverWeakForms
import KS.Stability.Localization.TestRectangleZeroCurrents
import KS.Stability.Localization.RectangleWeightedMoment
import KS.Stability.Localization.BurgersCenteredCurrent
import KS.Stability.Localization.RectangleMemFourth
open Set MeasureTheory SchwartzMap Filter
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- The actual product-measure weak forms give both constant transport
and centered entropy for every physical test and contact speed. -/
theorem local_physical_centered_weak_forms (φ : ℕ → H1) (realφ : ∀ n,star (h1ToL2 (φ n))=h1ToL2 (φ n))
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
    ∀ w : Lp ℝ 4 μ,
      Tendsto (fun n => ∫ z,(U n z.1 z.2-w z)^4 ∂μ) atTop (𝓝 0) →
      ∀ p₀ : ℝ,
      (∫ z,Kt z.1 z.2+p₀*K 1 z.1 z.2 ∂μ)=0 ∧
      0≤∫ z,((w z-p₀)^2/2)*(Kt z.1 z.2+p₀*K 1 z.1 z.2)+((w z-p₀)^3/3)*K 1 z.1 z.2 ∂μ := by
  intro U cap μ w err p₀
  let l := -(1/2:ℝ)
  let h := (1/2:ℝ)
  have lh : l≤h := by norm_num [l,h]
  have cx := cK 1 (by decide)
  have zero := local_test_rectangle_zero_currents ab lh (K 0) Kt (K 1) cKt cx kdt (kdx 0 (by decide))
    (fun x _ => (faces x).1.trans (faces x).2.symm)
    (fun t ht => (walls 0 (by decide) t ht).2.trans (walls 0 (by decide) t ht).1.symm)
  obtain ⟨it,ix,zt,zx⟩ := zero
  have wt (k : ℕ) (kp : 0<k) (k4 : k≤4) := local_rectangle_weighted_moment ab lh Kt cKt w k kp k4
  have wx (k : ℕ) (kp : 0<k) (k4 : k≤4) := local_rectangle_weighted_moment ab lh (K 1) cx w k kp k4
  let tx := Function.uncurry Kt
  let xx := Function.uncurry (K 1)
  have im : Integrable (fun z => tx z*w z+xx z*(w z)^2/2) μ := by
    have u1 : Integrable (fun z => Kt z.1 z.2*w z) μ := by simpa only [pow_one] using wt 1 (by decide) (by decide)
    exact u1.add ((wx 2 (by decide) (by decide)).div_const 2)
  have ie : Integrable (fun z => tx z*(w z)^2/2+xx z*(w z)^3/3) μ :=
    ((wt 2 (by decide) (by decide)).div_const 2).add ((wx 3 (by decide) (by decide)).div_const 3)
  have wi := MemLp.integrable_norm_pow (p:=4) (Lp.memLp w) (by decide)
  have ei (n : ℕ) : Integrable (fun z => (U n z.1 z.2-w z)^4) μ := by
    have cu : ContinuousOn (Function.uncurry (U n)) (Icc a b ×ˢ Icc l h) := by
      simpa only [U,Function.uncurry_def,iteratedDeriv_zero] using finite_HL_joint_slow_jet (φ n) (realφ n) (p:=p n) (x₀:=x₀ n) (l:=l) (h:=h) (pos n) 0 (by decide)
    have um := local_rectangle_mem_fourth _ _ _ _ _ ab lh cu
    have E := MemLp.integrable_norm_pow (p:=4) (um.sub (Lp.memLp w)) (by decide)
    simpa only [Function.uncurry_def,Pi.sub_apply,Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)] using E
  obtain ⟨mass,ent⟩ := local_physical_receiver_weak_forms φ realφ p epoch x₀ r L σ a b M A ab short hM lp hs sq pos sn ratio
    K Kt cK cKt kdx kdt walls faces test cap w (Lp.stronglyMeasurable w)
    (by simpa only [Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)] using wi) ei err
    (by simpa only [tx,xx,Function.uncurry_def,pow_one,div_one,add_comm,show (1:ℕ)+1=2 by decide,Nat.cast_one,show (1:ℝ)+1=2 by norm_num] using im)
    (by simpa only [tx,xx,Function.uncurry_def,add_comm,show (2:ℕ)+1=3 by decide,Nat.cast_ofNat,show (1:ℝ)+2=3 by norm_num,show (2:ℝ)+1=3 by norm_num] using ie)
  constructor
  · have eq := integral_add it (ix.const_mul p₀)
    change (∫ z,Function.uncurry Kt z+p₀*Function.uncurry (K 1) z ∂_) = _ at eq
    rw [integral_const_mul] at eq
    change (∫ z,Function.uncurry Kt z ∂_)=0 at zt
    change (∫ z,Function.uncurry (K 1) z ∂_)=0 at zx
    rw [zt,zx,mul_zero,add_zero] at eq
    exact eq
  · apply local_centered_entropy_current μ (fun z => w z) tx xx p₀ it ix im ie zt zx
    · simpa only [tx,xx,Function.uncurry_def,pow_one,div_one,add_comm,show (1:ℕ)+1=2 by decide,Nat.cast_one,show (1:ℝ)+1=2 by norm_num] using mass
    · simpa only [tx,xx,Function.uncurry_def,add_comm,show (2:ℕ)+1=3 by decide,Nat.cast_ofNat,show (1:ℝ)+2=3 by norm_num,show (2:ℝ)+1=3 by norm_num] using ent
end KS.Stability
