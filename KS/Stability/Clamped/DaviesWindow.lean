import KS.Stability.Clamped.DaviesPhysicalWeight
import KS.Stability.Clamped.DaviesRectangleTrace
import KS.Stability.Clamped.DaviesCutJets

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal
namespace KS.Stability

/-- Space-time energy inequality on the actual cutoff rectangle. The
residual is exactly the cut weak source minus the spatial generator. -/
theorem davies_window (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (p : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T p P) (ρ : Schwartz)
    (hc : HasCompactSupport (ρ : ℝ → ℂ)) (hr : ∀ x, (ρ x).im = 0)
    (u v : TimeInterval T) (hu : 0 < (u : ℝ)) (huv : (u : ℝ) ≤ v)
    (m z Q : ℝ) (hm : 1 ≤ |m|) (χ : ℝ → ℝ) (hχ : ContDiff ℝ 4 χ)
    {l r : ℝ} (hlr : l ≤ r) (hl : χ l = 0) (hr' : χ r = 0) (hdl : deriv χ l = 0) (hdr : deriv χ r = 0)
    (hM : ∀ t ∈ Icc ((s : ℝ)+u) ((s : ℝ)+v), ∀ x ∈ Icc l r, |physicalKSHeightSlope φ hφ t x| ≤ |m|^3)
    (hQ : ∀ t ∈ Icc ((s : ℝ)+u) ((s : ℝ)+v), ∀ x ∈ Icc l r, |deriv (physicalKSHeightSlope φ hφ t) x| ≤ Q * |m|^4) :
    let a := (s : ℝ)+(u : ℝ)
    let c := (s : ℝ)+(v : ℝ)
    let w := daviesWeight m z
    let V := linearizedHeightRegularizedValue φ hφ s T p P (centeredLinearizedHeightKernel ρ)
    let U := physicalKSHeightSlope φ hφ
    let Y := fun t x => χ x*V t x
    let S := fun t x => χ x*(linearizedHeightWeakRHS φ hφ s T P (centeredLinearizedHeightKernel ρ x) (t-s)).re
    let G := fun t x => -iteratedDeriv 4 (Y t) x-iteratedDeriv 2 (Y t) x-U t x*deriv (Y t) x
    let J := fun t x => w x*Y t x*(S t x-G t x)
    let rate := ((53+Q)/2)*m^4
    (∫ x in l..r, w x*((Y c x)^2/2-(Y a x)^2/2)) +
      (∫ t in a..c, ∫ x in l..r, w x*(iteratedDeriv 2 (Y t) x)^2)/2 ≤
      rate*(∫ t in a..c, ∫ x in l..r, w x*(Y t x)^2) + ∫ t in a..c, ∫ x in l..r, J t x := by
  intro a c w V U Y S G J rate
  let rect := Icc a c ×ˢ Icc l r
  let tI (t : ℝ) : TimeInterval T := Set.projIcc 0 (T : ℝ) T.property (t-s)
  have htI (t : ℝ) (ht : t ∈ Icc a c) : (tI t : ℝ) = t-s := by
    have H : t-s ∈ Icc 0 (T : ℝ) :=
      ⟨by linarith only [ht.1,u.property.1,show a=(s : ℝ)+u from rfl],
       by linarith only [ht.2,v.property.2,show c=(s : ℝ)+v from rfl]⟩
    exact congrArg Subtype.val (Set.projIcc_of_mem (a := 0) (b := (T : ℝ)) T.property H)
  have htt (t) (ht : t ∈ Icc a c) : (s : ℝ)+(tI t : ℝ)=t := by rw [htI t ht]; ring
  have hac : a ≤ c := add_le_add_right huv _
  have sub : rect ⊆ Icc ((s : ℝ)+(u : ℝ)) ((s : ℝ)+(T : ℝ)) ×ˢ Icc l r :=
    fun _ hz => ⟨⟨hz.1.1,hz.1.2.trans (add_le_add_right v.property.2 _)⟩,hz.2⟩
  have hpos : rect ⊆ Ioi (0 : ℝ) ×ˢ univ := fun _ hz =>
    ⟨(show (0 : ℝ) < a from add_pos_of_pos_of_nonneg (show (0:ℝ) < s from hs) u.property.1).trans_le hz.1.1,mem_univ _⟩
  have hjet (i : ℕ) (hi : i ≤ 4) : ContinuousOn (fun q : ℝ × ℝ => iteratedDeriv i (Y q.1) q.2) rect := by
    apply (davies_cut_jet_continuous φ hφ s T p P hP ρ hc χ hχ i hi).continuousOn.congr
    intro q hq
    change iteratedDeriv i (Y q.1) q.2 = iteratedDeriv i (Y ((s : ℝ)+(tI q.1 : ℝ))) q.2
    rw [htt q.1 hq.1]
  have hY : ContinuousOn (Function.uncurry Y) rect := by
    change ContinuousOn (fun q : ℝ × ℝ => Y q.1 q.2) rect
    simpa only [iteratedDeriv_zero] using hjet 0 (by decide)
  have h₁ := hjet 1 (by decide)
  simp only [iteratedDeriv_one] at h₁
  have hU : ContinuousOn (Function.uncurry U) rect := continuousOn_const.mul
    (Complex.continuous_re.comp_continuousOn ((continuousOn_iteratedDeriv_globalHeightRepresentativeTime_joint
      φ hφ 1 (by decide)).mono hpos))
  have hG : ContinuousOn (Function.uncurry G) rect := ((hjet 4 (by decide)).neg.sub (hjet 2 (by decide))).sub (hU.mul h₁)
  have hS : ContinuousOn (Function.uncurry S) rect :=
    (hχ.continuous.comp continuous_snd).continuousOn.mul
      ((hP.regularized_kernel_joint_continuity φ hφ s T (timeNNReal u) hs hu u.property.2 p P ρ hc hr hlr).2.mono sub)
  have hw := (davies_weight_caps m z).1.continuous
  have hwc : ContinuousOn (fun q : ℝ × ℝ => w q.2) rect := (hw.comp continuous_snd).continuousOn
  have hi (F : ℝ × ℝ → ℝ) (hF : ContinuousOn F rect) :
      IntervalIntegrable (fun t => ∫ x in l..r, F (t,x)) volume a c := by
    have HF : Integrable F ((volume.restrict (Ioc a c)).prod (volume.restrict (Ioc l r))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact ((boundedMeasurableOnRect_of_continuousOn hac hlr F hF).integrableOn
        (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hac).mpr
    exact HF.integral_prod_left.congr (.of_forall fun t => (intervalIntegral.integral_of_le hlr).symm)
  let F := fun t => ∫ x in l..r, w x*(Y t x*S t x)
  let D := fun t => ∫ x in l..r, w x*(iteratedDeriv 2 (Y t) x)^2
  let N := fun t => ∫ x in l..r, w x*(Y t x)^2
  let E := fun t => ∫ x in l..r, J t x
  have hF : IntervalIntegrable F volume a c := hi _ (hwc.mul (hY.mul hS))
  have hD : IntervalIntegrable D volume a c := hi _ (hwc.mul ((hjet 2 (by decide)).pow 2))
  have hN : IntervalIntegrable N volume a c := hi _ (hwc.mul (hY.pow 2))
  have hE : IntervalIntegrable E volume a c := hi _ ((hwc.mul hY).mul (hS.sub hG))
  have H (t : ℝ) (ht : t ∈ Icc a c) : F t + D t / 2 ≤ rate*N t + E t := by
    have hp : 0 < (tI t : ℝ) := by rw [htI t ht]; linarith only [ht.1,hu,show a=(s : ℝ)+u from rfl]
    have H := davies_physical_weight φ hφ s T hs p P hP ρ hc hr (tI t) hp m z Q hm χ hχ hlr hl hr' hdl hdr
      (by rw [htt t ht]; exact hM t ht) (by rw [htt t ht]; exact hQ t ht)
    dsimp only at H
    rw [htt t ht,htI t ht] at H
    have hV : ContDiff ℝ 4 (V t) := htt t ht ▸ hP.regularizedValue_contDiff_four φ hφ s T p P ρ hc (tI t)
    have hsrc (x : ℝ) := hP.regularized_RHS_with_drift_error φ hφ s T hs p P ρ hc hr (tI t) x
    dsimp only at hsrc
    simp_rw [htt t ht,htI t ht] at hsrc
    have he (x : ℝ) : S t x-G t x = linearizedHeightCutoffSource χ (V t) (U t) x+
        χ x*centeredLinearizedHeightDriftError ρ (U t) (fun y => (h1D1 (P (tI t)) y).re) x := by
      have hcut := linearizedHeightCutoffSource_eq χ (V t) (U t) hχ hV x
      change χ x * _ = G t x+linearizedHeightCutoffSource χ (V t) (U t) x at hcut
      dsimp only [S]
      rw [hsrc,mul_add,hcut]
      ring
    change _ ≤ _ + ∫ x in l..r, w x*Y t x*(S t x-G t x)
    simp_rw [he]
    simpa only [F,D,N,rate,w,V,U,S,Y,mul_assoc] using H
  have HT := intervalIntegral.integral_mono_on (μ := volume) hac
    (hF.add (hD.div_const 2)) ((hN.const_mul rate).add hE) H
  change (∫ t in a..c, F t+D t/2) ≤ ∫ t in a..c, rate*N t+E t at HT
  rw [intervalIntegral.integral_add hF (hD.div_const 2),intervalIntegral.integral_add (hN.const_mul rate) hE,
    intervalIntegral.integral_div,intervalIntegral.integral_const_mul] at HT
  rw [davies_rectangle_trace φ hφ s T hs p P hP ρ hc hr w χ hw hχ.continuous u v hu huv hlr]
  exact HT

end KS.Stability