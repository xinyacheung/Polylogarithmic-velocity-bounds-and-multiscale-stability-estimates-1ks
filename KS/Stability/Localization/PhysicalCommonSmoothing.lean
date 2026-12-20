import KS.Stability.Localization.PhysicalSmoothingDiagonal
import KS.Stability.Localization.PhysicalSmoothMomentContinuity
import KS.Stability.Localization.PhysicalSmoothMomentPrices
import KS.Stability.Localization.SmoothJetsFromPhysicalPrices
import KS.Stability.Localization.RectangleMemFourth
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff
namespace KS.Stability
/-- The diagonal Gibbs approximation uses one sequence of genuine
heights for both strong jets. Only the physical shift, square mass
and strong velocity convergence on this same rectangle are spent. -/
theorem local_physical_common_smoothing (φ : ℕ→H1) (realφ : ∀ n,star (h1ToL2 (φ n))=h1ToL2 (φ n))
    (p epoch x₀ r L : ℕ→ℝ) (a b M D : ℝ) (ab : a≤b) (mp : 0≤M) (dp : 0≤D)
    (lp : ∀ n,0<L n) (pos : ∀ n t,t∈Icc a b → 0<epoch n+(r n)^4*(L n*t))
    (vn : Tendsto (fun n => ((L n)^3)⁻¹) atTop (𝓝 0)) (en : Tendsto (fun n => (r n)^2/L n) atTop (𝓝 0)) :
    let U := fun n => finiteProtectedHLSlowVelocity (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    let H := fun n => finiteProtectedHLSlowHeight (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (-(1/2):ℝ) (1/2)))
    let R := Icc a b ×ˢ Icc (-(1/2):ℝ) (1/2)
    (∀ n t,t∈Icc a b → (∫ y in (-1:ℝ)..1,(U n t y)^2)≤M) →
    (∀ n h,h∈Icc (0:ℝ) (1/8) → (∫ t in a..b,∫ x in (-(1/2):ℝ)..1/2,(U n t (x+h)-U n t x)^4)≤D*Real.sqrt h) →
    ∀ w : Lp ℝ 4 μ,Tendsto (fun n => ∫ z,(U n z.1 z.2-w z)^4 ∂μ) atTop (𝓝 0) →
    ∃ (s : ℕ→ℝ) (k : ℕ→ℝ→ℝ) (π : ℕ→Measure ℝ) (N : ℕ→ℕ) (T : ℕ→ℝ→ℝ→ℝ),
    Tendsto s atTop (𝓝 0) ∧ Tendsto N atTop atTop ∧
    (∀ j,0<s j ∧ 2*s j≤1/8 ∧ IsProbabilityMeasure (π j) ∧ ContDiff ℝ 4 (k j) ∧
      Function.support (k j)⊆Ioo (s j) (2*s j) ∧ (∀ᵐ h ∂π j,h∈Ioo (s j) (2*s j)) ∧
      ∀ f : ℝ→ℝ,(∫ h,f h ∂π j)=∫ h,k j h*f h) ∧
    let S := fun j t c => ∫ h,H (N j) t (c+h) ∂π j
    let X := fun j (z : ℝ×ℝ) => ∫ h,U (N j) z.1 (z.2+h) ∂π j
    (∀ j,ContinuousOn (Function.uncurry (T j)) R ∧ ∀ t∈Ioo a b,∀ c∈Icc (-(1/2):ℝ) (1/2),
      HasDerivAt (fun v => S j v c) (T j t c) t) ∧
    (∀ j,Integrable (fun z => (X j z-w z)^4) μ) ∧
    (∀ j,Integrable (fun z => (T j z.1 z.2+(w z)^2/2)^2) μ) ∧
    Tendsto (fun j => ∫ z,(X j z-w z)^4 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun j => ∫ z,(T j z.1 z.2+(w z)^2/2)^2 ∂μ) atTop (𝓝 0) := by
  intro U H μ R mass shifts w strong
  obtain ⟨s,k,π,Dk,N,sn,Nn,P,pay⟩ := local_physical_smoothing_diagonal _ _ vn en M mp
  let (j : ℕ) := (P j).2.2.1
  have sm (j : ℕ) : 2*s j<1/2 := lt_of_le_of_lt (P j).2.1 (by norm_num)
  have kp (j : ℕ) := (P j).2.2.2.1
  have supp (j : ℕ) := (P j).2.2.2.2.1
  have ps (j : ℕ) := (P j).2.2.2.2.2.1
  have den (j : ℕ) := (P j).2.2.2.2.2.2.1
  choose T ct dt using fun j => local_physical_continuous_time_slot (φ (N j)) (realφ (N j)) (p (N j)) (epoch (N j)) (x₀ (N j)) (r (N j)) (L (N j)) a b ab (lp (N j)) (pos (N j)) (k j) (π j) (s j) (P j).1 (sm j) (kp j) (supp j) (den j)
  refine ⟨s,k,π,N,T,sn,Nn,fun j => ⟨(P j).1,(P j).2.1,inferInstance,kp j,supp j,ps j,den j⟩,?_⟩
  intro S X
  have sub : R⊆Icc a b ×ˢ Set.univ := fun z hz => ⟨hz.1,mem_univ _⟩
  refine ⟨fun j => ⟨(ct j).mono sub,dt j⟩,?_⟩
  let m := fun j t c => ∫ h,(U (N j) t (c+h))^2 ∂π j
  let Q := fun j => D*Real.sqrt (2*s j)
  have cu (j : ℕ) : ContinuousOn (Function.uncurry (U (N j))) (Icc a b ×ˢ Icc (-1:ℝ) 1) := by
    simpa only [Function.uncurry_def,iteratedDeriv_zero] using finite_HL_joint_slow_jet (φ (N j)) (realφ (N j)) (p:=p _) (x₀:=x₀ _) (l:=(-1:ℝ)) (h:=1) (pos (N j)) 0 (by decide)
  have mem (f : ℝ→ℝ→ℝ) (cf : ContinuousOn (Function.uncurry f) R) := local_rectangle_mem_fourth f a b (-(1/2)) (1/2) ab (by norm_num) cf
  have lu (j : ℕ) := mem (U (N j)) ((cu j).mono (fun z hz => ⟨hz.1,by exact ⟨by linarith only [hz.2.1],by linarith only [hz.2.2]⟩⟩))
  have lm (j : ℕ) := mem (m j) (local_physical_smooth_moment_continuity a b ab _ (cu j) _ _ _ (P j).1 (sm j) (kp j).continuous (supp j) (den j))
  have lx (j : ℕ) : MemLp (X j) 4 μ := by
    have slots := local_physical_smooth_space_slots (φ (N j)) (realφ (N j)) (p (N j)) (epoch (N j)) (x₀ (N j)) (r (N j)) (L (N j)) a b ab (lp (N j)) (pos (N j)) (k j) (π j) (s j) (P j).1 (sm j) (kp j).continuous (supp j) (ps j) (den j)
    simpa only [X,Function.uncurry_def,iteratedDeriv_zero] using mem _ (slots.1 0 (by decide))
  have err (j : ℕ) := local_time_slot_ae_unique a b (-(1/2)) (1/2) (S j) (T j) (m j) _
    (dt j) (fun t ht c hc => ((P j).2.2.2.2.2.2.2.2 (φ (N j)) (realφ (N j)) (p (N j)) (epoch (N j)) (x₀ (N j)) (r (N j)) (L (N j)) a b c t (lp (N j)) (pos (N j)) ht hc (mass _ t (mem_Icc_of_Ioo ht))).2)
  have P4 {f : ℝ×ℝ→ℝ} (hf : MemLp f 4 μ) : Integrable (fun z => (f z)^4) μ := by
    simpa only [Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)] using hf.integrable_norm_pow (p:=4) (by decide)
  have price (j : ℕ) := local_physical_smooth_moment_prices a b (s j) (Q j) ab (P j).1 (sm j)
    (U (N j)) (fun z => w z) (cu j) (k j) (π j) (supp j) (ps j) (den j)
    (fun h hh => (shifts _ h ⟨(P j).1.le.trans hh.1,hh.2.trans (P j).2.1⟩).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh.2) dp)) (P4 (Lp.memLp w)) (P4 ((lu j).sub (Lp.memLp w)))
  let : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp⟩
  let : IsFiniteMeasure (volume.restrict (Ioc (-(1/2):ℝ) (1/2))) := ⟨by simp⟩
  let : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  exact local_smooth_jets_from_physical_prices μ (fun j => Function.uncurry (U (N j))) X (fun j => Function.uncurry (m j)) (fun j => Function.uncurry (T j)) w Q _ lu lx lm
    (fun j => mem _ ((ct j).mono sub)) err pay (by simpa only [Q,mul_zero,Real.sqrt_zero] using ((sn.const_mul 2).sqrt).const_mul D)
    (strong.comp Nn) (fun j => (price j).1) (fun j => (price j).2)

end KS.Stability
