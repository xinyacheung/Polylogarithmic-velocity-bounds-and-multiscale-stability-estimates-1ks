import KS.Stability.Localization.HeightSmoothedPhysicalSlots
import KS.Stability.Localization.PhysicalSquareMollificationError
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Fixed physical radii and their true weak time-slot constants are
chosen first. Then regularization indices go to infinity sufficiently
fast to pay those constants, without modifying the physical sequence. -/
theorem local_physical_smoothing_diagonal (ν η : ℕ→ℝ)
    (vn : Tendsto ν atTop (𝓝 0)) (en : Tendsto η atTop (𝓝 0))
    (M : ℝ) (mp : 0≤M) :
    ∃ (s : ℕ→ℝ) (k : ℕ→ℝ→ℝ) (π : ℕ→Measure ℝ) (D : ℕ→ℝ) (N : ℕ→ℕ),
    Tendsto s atTop (𝓝 0) ∧ Tendsto N atTop atTop ∧
    (∀ j,0<s j ∧ 2*s j≤1/8 ∧ IsProbabilityMeasure (π j) ∧ ContDiff ℝ 4 (k j) ∧
      Function.support (k j)⊆Ioo (s j) (2*s j) ∧ (∀ᵐ h ∂π j,h∈Ioo (s j) (2*s j)) ∧
      (∀ f : ℝ→ℝ,(∫ h,f h ∂π j)=∫ h,k j h*f h) ∧ 0≤D j ∧
      ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch x₀ r L a b c t : ℝ),
      0<L → (∀ v∈Icc a b,0<epoch+r^4*(L*v)) → t∈Ioo a b → c∈Icc (-(1/2):ℝ) (1/2) →
      let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
      let H := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
      let S := fun v y => ∫ h,H v (y+h) ∂π j
      (∫ y in (-1:ℝ)..1,(U t y)^2)≤M →
      HasDerivAt (S t) (∫ h,U t (c+h) ∂π j) c ∧ ∃ q : ℝ,HasDerivAt (fun v => S v c) q t ∧
        |q+(∫ h,(U t (c+h))^2 ∂π j)/2|≤(|(L^3)⁻¹|+|r^2/L|)*D j*(2+M)) ∧
    Tendsto (fun j => (|ν (N j)|+|η (N j)|)*D j*(2+M)) atTop (𝓝 0) := by
  let s := fun j : ℕ => ((j:ℝ)+16)⁻¹/2
  have sp (j : ℕ) : 0<s j := by dsimp [s]; positivity
  have small (j : ℕ) : 2*s j≤1/8 := by
    have d : 0<(j:ℝ)+16 := by positivity
    have h : ((j:ℝ)+16)⁻¹≤1/8 := by rw [one_div]; exact (inv_le_inv₀ d (by norm_num : (0:ℝ)<8)).2 (by linarith only [Nat.cast_nonneg (α:=ℝ) j])
    dsimp [s]; linarith
  have sn : Tendsto s atTop (𝓝 0) := by
    have z := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(16:ℝ))))
    simpa only [s,zero_div,Function.comp_def] using z.div_const 2
  choose k π D₀ prob _ ck _ supp ps id _ using fun j => local_smooth_band_kernel (s j) (sp j)
  let (j : ℕ) := prob j
  choose D pd slots using fun j => local_height_smoothed_physical_slots (k j) (π j) (s j) (sp j)
    (lt_of_le_of_lt (small j) (by norm_num)) (ck j) (supp j) (ps j) (id j)
  have every (j : ℕ) : ∃ n : ℕ,j≤n ∧ (|ν n|+|η n|)*D j*(2+M)≤s j := by
    have lim := ((vn.abs.add en.abs).mul_const (D j)).mul_const (2+M)
    simp only [abs_zero,add_zero,zero_mul] at lim
    exact ((eventually_ge_atTop j).and ((lim.eventually_lt_const (sp j)).mono fun _ h => h.le)).exists
  choose N hN using every
  refine ⟨s,k,π,D,N,sn,tendsto_atTop_mono (fun j => (hN j).1) tendsto_id,?_,?_⟩
  · intro j
    exact ⟨sp j,small j,prob j,ck j,supp j,ps j,id j,pd j,fun φ hφ p e x r L a b c t => slots j φ hφ p e x r L a b M c t⟩
  · exact squeeze_zero (fun j => by have := pd j; positivity) (fun j => (hN j).2) sn
end KS.Stability
