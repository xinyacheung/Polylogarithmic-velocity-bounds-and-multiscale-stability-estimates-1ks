import KS.Stability.Clamped.DaviesBulkLimits
import KS.Stability.Clamped.DaviesWindowSplit
import KS.Stability.Clamped.DaviesResidualLimit

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ENNReal Topology
namespace KS.Stability

/-- Receiver-weighted mass on the whole line at a fixed smoothing scale.
Only the actual drift commutator survives removal of the outer cutoff. -/
theorem davies_regularized_line (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (p : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T p P) (ρ : Schwartz) (ε : ℝ)
    (hc : HasCompactSupport (ρ : ℝ → ℂ)) (hr : ∀ x, (ρ x).im = 0)
    (hp : ∀ x, 0 ≤ (ρ x).re) (hmass : (∫ x, (ρ x).re) = 1) (hε : ∀ x, ε < |x| → (ρ x).re = 0)
    (u v : TimeInterval T) (hu : 0 < (u : ℝ)) (huv : (u : ℝ) ≤ v)
    (m z Q : ℝ) (hm : 1 ≤ |m|)
    (hM : ∀ t ∈ Icc ((s : ℝ)+u) ((s : ℝ)+v), ∀ x, |physicalKSHeightSlope φ hφ t x| ≤ |m|^3)
    (hQ : ∀ t ∈ Icc ((s : ℝ)+u) ((s : ℝ)+v), ∀ x, |deriv (physicalKSHeightSlope φ hφ t) x| ≤ Q * |m|^4) :
    let a := (s : ℝ)+(u : ℝ); let c := (s : ℝ)+(v : ℝ)
    let μ := (volume.restrict (Ioc a c)).prod (volume : Measure ℝ)
    let ti := fun t => Set.projIcc 0 (T : ℝ) T.property (t-s)
    let τ := fun t => (s : ℝ)+(ti t : ℝ)
    let w := daviesWeight m z
    let V := linearizedHeightRegularizedValue φ hφ s T p P (centeredLinearizedHeightKernel ρ)
    ∃ C : ℝ × ℝ → ℝ, Continuous C ∧ (∀ t ∈ Icc a c, ∀ x, C (t,x) = centeredLinearizedHeightDriftError ρ
      (physicalKSHeightSlope φ hφ t) (fun y => (h1D1 (P (ti t)) y).re) x) ∧
      Integrable (fun q => (C q)^2) μ ∧
      (∫ x, w x*((V c x)^2/2-(V a x)^2/2)) ≤
        ((53+Q)/2)*m^4*(∫ q, w q.2*(V (τ q.1) q.2)^2 ∂μ) + ∫ q, w q.2*(V (τ q.1) q.2*C q) ∂μ := by
  intro a c μ ti τ w V
  have hac : a ≤ c := add_le_add_right huv _
  obtain ⟨hw,hW⟩ := davies_weight_caps m z
  have hb (x : ℝ) : |w x| ≤ 1 := (abs_of_pos (hW x).1).trans_le (hW x).2.1
  obtain ⟨_,_,H⟩ := davies_bulk_limits φ hφ s T p P hP u v hu huv w hw.continuous.measurable hb
  obtain ⟨C,hC,he,hCs,_,HG⟩ := H ρ ε hc hr hp hmass hε
  refine ⟨C,hC,he,hCs,?_⟩
  let g := fun q : ℝ × ℝ => w q.2*(V (τ q.1) q.2)^2
  let d := fun q : ℝ × ℝ => w q.2*(V (τ q.1) q.2*C q)
  have hg := HG g (Set.mem_insert _ _)
  have hd := HG d (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let R (n : ℕ) := (n : ℝ)+1
  let χ (n : ℕ) := physicalLinearizedHeightCutoff (R n)
  let A (n : ℕ) t := ∫ x in -(3*R n)..3*R n, w x*(χ n x*V t x*linearizedHeightCutoffSource (χ n) (V t) (physicalKSHeightSlope φ hφ t) x)
  let J (f : ℝ × ℝ → ℝ) (n : ℕ) t := ∫ x in -(3*R n)..3*R n, (χ n x)^2*f (t,x)
  obtain ⟨hAi,hAl⟩ := davies_cutoff_error_tendsto φ hφ s T hs p P hP ρ hc hr u v huv w hw.continuous.measurable hb
  have hdi := (davies_rectangle_limit hac d hd.1).1
  let e := fun x => w x*((V c x)^2/2-(V a x)^2/2)
  obtain ⟨_,_,hV₂⟩ := hP.regularized_jet_sq_integral φ hφ s T p P ρ hc hr 0
  have hi (t : TimeInterval T) : Integrable (fun x => (V ((s : ℝ)+t) x)^2) volume := by
    simpa only [iteratedDeriv_zero] using (hV₂ t).1
  have hei : Integrable e volume := (((hi v).div_const 2).sub ((hi u).div_const 2)).bdd_mul
    hw.continuous.aestronglyMeasurable (.of_forall hb)
  let Z (n : ℕ) := ∫ x in -(3*R n)..3*R n, (χ n x)^2*e x
  have hτ (t : ℝ) (ht : t ∈ Icc a c) : τ t = t := by
    have Ht : t-s ∈ Icc 0 (T : ℝ) := by
      change (s : ℝ)+u ≤ t ∧ t ≤ (s : ℝ)+v at ht
      exact ⟨by linarith only [ht.1,u.property.1],by linarith only [ht.2,v.property.2]⟩
    have E := congrArg Subtype.val (Set.projIcc_of_mem (a := 0) (b := (T : ℝ)) T.property Ht)
    change (s : ℝ)+(_ : ℝ)=t; rw [E]; ring
  let rate := ((53+Q)/2)*m^4
  have HN (n : ℕ) : Z n ≤ rate*(∫ t in a..c, J g n t)+(∫ t in a..c,A n t)+(∫ t in a..c,J d n t) := by
    let l := -(3*R n); let r := 3*R n
    have hR : 0 < R n := by dsimp [R]; positivity
    have hLR : l ≤ r := by dsimp [l,r]; linarith
    have hzero (x) (hx : 2*R n < |x|) : χ n x = 0 ∧ deriv (χ n) x = 0 := by
      have H := (physicalLinearizedHeightCutoff_geometry hR x).2.2.2 hx
      exact ⟨H 0,by simpa only [iteratedDeriv_one] using H 1⟩
    have H1 := hzero l (by dsimp [l]; rw [abs_neg,abs_of_pos (by positivity)]; linarith)
    have H2 := hzero r (by dsimp [r]; rw [abs_of_pos (by positivity)]; linarith)
    have hχ := physicalLinearizedHeightCutoff_smooth (R n)
    have H := davies_window φ hφ s T hs p P hP ρ hc hr u v hu huv m z Q hm (χ n) hχ
      hLR H1.1 H2.1 H1.2 H2.2 (fun t ht x _ => hM t ht x) (fun t ht x _ => hQ t ht x)
    have E := davies_residual_split φ hφ s T hs p P hP ρ hc hr w (χ n) hw.continuous hχ u v huv
      hLR C hC he (hAi n) (hdi n)
    dsimp only at H E
    rw [E] at H
    let Y := fun t x => χ n x*V t x
    have HZ : (∫ x in l..r, w x*((Y c x)^2/2-(Y a x)^2/2))= Z n := by
      apply intervalIntegral.integral_congr; intro x _; dsimp [Y,e]; ring
    have HJ : (∫ t in a..c, ∫ x in l..r, w x*(Y t x)^2) = ∫ t in a..c, J g n t := by
      apply intervalIntegral.integral_congr; intro t ht; rw [uIcc_of_le hac] at ht
      apply intervalIntegral.integral_congr; intro x _; dsimp only [g,Y]; rw [hτ t ht]; ring
    have HD : 0 ≤ ∫ t in a..c, ∫ x in l..r, w x*(iteratedDeriv 2 (Y t) x)^2 :=
      intervalIntegral.integral_nonneg hac fun t _ => intervalIntegral.integral_nonneg hLR fun x _ =>
        mul_nonneg (hW x).1.le (sq_nonneg _)
    change (∫ x in l..r, w x*((Y c x)^2/2-(Y a x)^2/2)) + _/2 ≤
      rate*(∫ t in a..c, ∫ x in l..r,w x*(Y t x)^2)+((∫ t in a..c,A n t)+(∫ t in a..c,J d n t)) at H
    rw [HZ,HJ] at H
    linarith only [H,HD]
  have hZ := physical_cutoff_rectangle_trace e hei
  have hRHS := (((hg.2.const_mul rate).add hAl).add hd.2)
  simpa only [add_zero] using le_of_tendsto_of_tendsto hZ hRHS (.of_forall HN)

end KS.Stability