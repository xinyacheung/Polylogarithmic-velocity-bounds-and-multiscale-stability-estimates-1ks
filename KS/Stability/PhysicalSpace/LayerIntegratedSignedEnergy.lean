import KS.Stability.Estimates.SignedFubini
import KS.Stability.PhysicalSpace.LayerTrueInitialEnergy
import KS.Stability.PhysicalSpace.LayerSignedFields
import KS.Stability.Estimates.WeakJetConjugatedL2
import KS.Stability.PhysicalSpace.ActualSignedLayerBudget

open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology BigOperators

namespace KS.Stability

set_option maxHeartbeats 3200000 in
/-- Integrate the actual signed layer budget through the initial trace
of the very same primitive. The absolute foot bounds apply along all
actual sampled chords, and the pressure q/2 remains a signed integral. -/
theorem IsPhysicalLinearizedHeight.layer_energy_signed_from_initial {k : ℕ}
    (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0) (hs : 0 < s)
    (P₀ : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P) (c₀ : TimeInterval T) (hc₀ : 0 < (c₀ : ℝ))
    (h θ V E : Fin k → ℝ) (hh : ∀ j, 0 < h j) (hθ : ∀ j, 0 ≤ θ j) (hV : ∀ j, 0 ≤ V j)
    (C Q : ℝ) (hbudget : 513*C^2*(∑ j, θ j*V j^(2/3 : ℝ))^3 ≤ 2)
    (hq : ∀ t ∈ Icc (s : ℝ) ((s : ℝ)+(c₀ : ℝ)), ∀ x,
      |deriv (physicalKSHeightSlope φ hφ t) x| ≤ Q)
    (hd : ∀ t ∈ Icc (s : ℝ) ((s : ℝ)+(c₀ : ℝ)), ∀ j x,
      |deriv (physicalKSHeightGap φ hφ (h j) t) x| ≤ C*V j)
    (hE : ∀ t ∈ Icc (s : ℝ) ((s : ℝ)+(c₀ : ℝ)), ∀ j x,
      ∀ y ∈ Icc (physicalKSLeftFoot φ hφ (h j) (a := (s : ℝ)) (b := (s : ℝ)+(c₀ : ℝ)) (le_add_of_nonneg_right c₀.property.1) (t,x))
        (physicalKSRightFoot φ hφ (h j) (a := (s : ℝ)) (b := (s : ℝ)+(c₀ : ℝ)) (le_add_of_nonneg_right c₀.property.1) (t,x)),
        |physicalKSHeightLinearTerm φ hφ t y| ≤ E j) :
    let a := (s : ℝ)
    let c := (s : ℝ)+(c₀ : ℝ)
    let hac : a ≤ c := le_add_of_nonneg_right c₀.property.1
    let μ := ((volume : Measure ℝ).restrict (Ioc a c)).prod (volume : Measure ℝ)
    let F := physicalLayerWeakJetCoefficients φ hφ h θ hac
    let D := physicalLayerSignedFields φ hφ h θ hac
    let z := (∑ j, θ j)*Q
    let K := 4+(1+65*z^2)/4+17*(z^2+(∑ j, θ j/h j)^2)+(∑ j, θ j*E j)/2
    let Et := fun u : TimeInterval T => ∫ x,
      (Real.exp (-(∑ j, physicalKSHeightWeight φ hφ (h j) (θ j) ((s : ℝ)+(u : ℝ)) x)) *
        (h1Representative (P u) x).re)^2/2
    ∃ (Z : C(Ioc (0 : ℝ) (T : ℝ),H2)) (J : Fin 3 → ℝ × ℝ → ℝ),
      (∀ j, Measurable (J j) ∧ MemLp (J j) 2 μ) ∧
      (∀ u : Ioc (0 : ℝ) (T : ℝ),
        h2ToL2 (Z u) = h1D1 (P ⟨u,⟨u.property.1.le,u.property.2⟩⟩) ∧
        ∀ x : ℝ, J 0 ((s : ℝ)+(u : ℝ),x) = (h1Representative (P ⟨u,⟨u.property.1.le,u.property.2⟩⟩) x).re ∧
          J 1 ((s : ℝ)+(u : ℝ),x) = (h2Representative0 (Z u) x).re ∧
          J 2 ((s : ℝ)+(u : ℝ),x) = (h2Representative1 (Z u) x).re) ∧
      let Y := fun p => Real.exp (-F.1 p)*J 0 p
      let Y₂ := fun p => Real.exp (-F.1 p)*
        (J 2 p-2*F.2.1 p*J 1 p+((F.2.1 p)^2-F.2.2.1 p)*J 0 p)
      Et c₀-Et (initialTime T) + (∫ p, (Y₂ p)^2 ∂μ)/4 +
        (∫ p, D.2.2 p*(Y p)^2 ∂μ)/8 + (∫ p, D.2.1 p*(Y p)^2 ∂μ)/2 ≤
        (∫ p, D.1 p*(Y p)^2 ∂μ)/2+K*(∫ p, (Y p)^2 ∂μ) := by
  dsimp only
  let a := (s : ℝ)
  let c := (s : ℝ)+(c₀ : ℝ)
  have hac : a ≤ c := le_add_of_nonneg_right c₀.property.1
  let ν := (volume : Measure ℝ).restrict (Ioc a c)
  let μ := ν.prod (volume : Measure ℝ)
  let F := physicalLayerWeakJetCoefficients φ hφ h θ hac
  let D := physicalLayerSignedFields φ hφ h θ hac
  let z := (∑ j, θ j)*Q
  let K := 4+(1+65*z^2)/4+17*(z^2+(∑ j, θ j/h j)^2)+(∑ j, θ j*E j)/2
  obtain ⟨Z,J,hZ,hJ,hReal,hEnergy⟩ := hP.unmollified_layer_energy_from_initial
    φ hφ s T hs P₀ P c₀ hc₀ h θ hh hθ
  refine ⟨Z,J,hJ,fun u => ⟨hZ u,hReal u⟩,?_⟩
  let Y := fun p => Real.exp (-F.1 p)*J 0 p
  let Y₂ := fun p => Real.exp (-F.1 p)*
    (J 2 p-2*F.2.1 p*J 1 p+((F.2.1 p)^2-F.2.2.1 p)*J 0 p)
  let M := fun p => linearizedHeightWeakJetDensity (F.1 p) (F.2.1 p) (F.2.2.1 p)
    (F.2.2.2 p) (J 0 p) (J 1 p) (J 2 p)
  obtain ⟨hb,hA,hH,hm⟩ := physicalLayerWeakJetCoefficients_measurable φ hφ h θ hh hs hac
  obtain ⟨K₀,_,hK₀⟩ := physicalLayerWeakJetCoefficients_ae_bounded φ hφ h θ hh hs hac
  obtain ⟨hY,hY₂,hM⟩ := weak_jet_conjugated_L2 μ F.1 F.2.1 F.2.2.1 F.2.2.2 (J 0) (J 1) (J 2)
    hb hA hH hm K₀ hK₀ (hJ 0).2 (hJ 1).2 (hJ 2).2
  obtain ⟨hqTop,hGTop,hSTop⟩ := physicalLayerSignedFields_memLp φ hφ h θ V hh hθ hs hac Q C hq hd
  have hi (f : ℝ × ℝ → ℝ) (hf : MemLp f ∞ μ) : Integrable (fun p => f p*Y p^2) μ :=
    memLp_one_iff_integrable.mp (hf.fun_mul (r := 1) (memLp_one_iff_integrable.mpr hY.integrable_sq))
  have hiG := hi D.2.1 hGTop
  have hiS := hi D.2.2 hSTop
  have hiq := hi D.1 hqTop
  have hy₂ := hY₂.integrable_sq
  have hy := hY.integrable_sq
  have hSlice : ∀ᵐ t ∂ν,
      (∫ x, M (t,x))+(∫ x, Y₂ (t,x)^2)/4+
        (∫ x, D.2.2 (t,x)*Y (t,x)^2)/8+(∫ x, D.2.1 (t,x)*Y (t,x)^2)/2 ≤
        (∫ x, D.1 (t,x)*Y (t,x)^2)/2+K*(∫ x, Y (t,x)^2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    let u : Ioc (0 : ℝ) (T : ℝ) := ⟨t-s,⟨by linarith [ht.1],by linarith [ht.2,c₀.property.2]⟩⟩
    let v : TimeInterval T := ⟨u,⟨u.property.1.le,u.property.2⟩⟩
    have hu : (s : ℝ)+(u : ℝ) = t := by dsimp [u]; ring
    have htI : t ∈ Icc a c := ⟨ht.1.le,ht.2⟩
    let b := fun x => ∑ j, physicalKSHeightWeight φ hφ (h j) (θ j) t x
    let w := fun x => (h1Representative (P v) x).re
    let y := fun x => Real.exp (-b x)*w x
    have ht₀ := (show 0 < (s : ℝ) from hs).trans_le htI.1
    obtain ⟨hbd,_,K₁,hAd⟩ := physicalKSLayerWeight_spatial φ hφ h θ hh ht₀
    obtain ⟨hw,hw₁,hw₂,_,_,_⟩ := actual_slice (P v) (Z u) (hZ u)
    obtain ⟨hField,hSecond⟩ := physicalLayerWeakJetCoefficients_on_window φ hφ h θ hh hs hac htI
    have hR (x : ℝ) := hReal u x
    simp_rw [hu] at hR
    have hbEq (x : ℝ) : F.1 (t,x) = b x := (hField x).1
    have hAEq (x : ℝ) : F.2.1 (t,x) = deriv b x := (hField x).2.1
    have hyEq (x : ℝ) : Y (t,x) = y x := by
      change Real.exp (-F.1 (t,x))*J 0 (t,x) = _
      rw [hbEq x,(hR x).1]
    have hy₂Eq : (fun x => Y₂ (t,x)) =ᵐ[volume] deriv (deriv y) := by
      filter_upwards [hSecond,hAd.ae_differentiableAt_real] with x hx hAx
      have hw₁C : ContDiff ℝ 1 (deriv w) := hw.deriv'
      have hw₁d := hw₁C.differentiable (by norm_num)
      have hd₂ := (derivative2_exp_weight_mul (-1) x hbd (hw.differentiable (by norm_num)) hAx
        (hw₁d x)).deriv
      simp only [neg_one_mul,neg_sq,one_pow,one_mul] at hd₂
      change deriv (deriv y) x = _ at hd₂
      change deriv (deriv b) x = F.2.2.1 (t,x) at hx

      change Real.exp (-F.1 (t,x))*
        (J 2 (t,x)-2*F.2.1 (t,x)*J 1 (t,x)+((F.2.1 (t,x))^2-F.2.2.1 (t,x))*J 0 (t,x)) = _
      rw [hbEq x,hAEq x,← hx,(hR x).1,(hR x).2.1,(hR x).2.2,hd₂,hw₂,hw₁]
      ring
    have hBudget := (actual_signed_layer_budget φ hφ h θ V E hh hθ hV hs hac htI
      (P v) (Z u) (hZ u) C Q (hq t htI) (hd t htI) (hE t htI) hbudget).2
    have hM_eq (x : ℝ) : M (t,x) = linearizedHeightWeakJetDensity
        (F.1 (t,x)) (F.2.1 (t,x)) (F.2.2.1 (t,x)) (F.2.2.2 (t,x))
        (w x) (h2Representative0 (Z u) x).re (h2Representative1 (Z u) x).re := by
      dsimp only [M]
      rw [(hR x).1,(hR x).2.1,(hR x).2.2]
    have hq_eq (x : ℝ) : D.1 (t,x) = _ := (physicalLayerSignedFields_on_window φ hφ h θ hac htI x).1
    have hG_eq (x : ℝ) : D.2.1 (t,x) = _ := (physicalLayerSignedFields_on_window φ hφ h θ hac htI x).2.1
    have hS_eq (x : ℝ) : D.2.2 (t,x) = _ := (physicalLayerSignedFields_on_window φ hφ h θ hac htI x).2.2
    rw [integral_congr_ae (hy₂Eq.mono fun _ h => congrArg (· ^ (2 : ℕ)) h)]
    simp_rw [hM_eq,hq_eq,hG_eq,hS_eq,hyEq]
    exact hBudget
  have H := signed_fubini ν M (fun p => (Y₂ p)^2)
    (fun p => D.2.2 p*(Y p)^2) (fun p => D.2.1 p*(Y p)^2) (fun p => D.1 p*(Y p)^2)
    (fun p => (Y p)^2) K hM hy₂ hiS hiG hiq hy hSlice
  rw [← hEnergy]
  exact H

end KS.Stability