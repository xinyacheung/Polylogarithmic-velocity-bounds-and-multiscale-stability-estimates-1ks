import KS.Stability.Reverse.JointFlankSpatialCalculus
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

namespace FlankSpatialJet
variable {D : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ}

noncomputable def smoothMap (F : FlankSpatialJet D f) (g : ℝ → ℝ)
    (hg : ∀ p∈D,ContDiffAt ℝ 2 g (f p.1 p.2)) :
    FlankSpatialJet D (fun t x => g (f t x)) := by
  have H (p) (hp : p∈D) : ContDiffAt ℝ 1 (deriv g) (f p.1 p.2) :=
    (hg p hp).derivWithin (by decide)
  exact F.compose g (deriv g) (deriv (deriv g))
    (fun p hp => (hg p hp).continuousAt) (fun p hp => (H p hp).continuousAt)
    (fun p hp => ((H p hp).derivWithin (m:=0) (by decide)).continuousAt)
    (fun p hp => ((hg p hp).differentiableAt (by decide)).hasDerivAt)
    (fun p hp => ((H p hp).differentiableAt (by decide)).hasDerivAt)

noncomputable def ofJets (hs : ∀ p∈D,ContDiff ℝ 2 (f p.1))
    (h : ∀ n : ℕ,n≤2 → ContinuousOn (fun z : ℝ × ℝ => iteratedDeriv n (f z.1) z.2) D) :
    FlankSpatialJet D f := by
  refine ⟨fun t => deriv (f t),fun t => deriv (deriv (f t)),?_,?_,?_,?_,?_⟩
  · simpa only [iteratedDeriv_zero,Function.uncurry_def] using h 0 (by decide)
  · simpa only [iteratedDeriv_one,Function.uncurry_def] using h 1 (by decide)
  · simpa only [show (2 : ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_zero,Function.uncurry_def] using h 2 (by decide)
  · exact fun p hp => ((hs p hp).differentiable (by decide) p.2).hasDerivAt
  · exact fun p hp => ((hs p hp).differentiable_deriv_two p.2).hasDerivAt
end FlankSpatialJet

/-- The actual two moving sampled flanks, the physical slope, and the
normalized logarithmic gauge have continuous spatial jets together. -/
noncomputable def reverse_joint_flank_weight_jet (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) (R : ℝ) (hR : 0<R) {K : ℝ} (hK : 0<K)
    (r₀ r₁ : ℝ)
    {a b c d : ℝ} (ha : 0<a) (hab : a≤b) (hcd : c≤d) :
    let W := physicalTwoFlankWeight φ hφ R hR K r₀ r₁
    FlankSpatialJet (Icc a b ×ˢ Icc c d) W := by
  let D := Icc a b ×ˢ Icc c d
  let U := physicalKSHeightSlope φ hφ
  have hd : D ⊆ Ioi (0 : ℝ) ×ˢ univ := fun z hz => ⟨ha.trans_le hz.1.1,mem_univ _⟩
  let Uj : FlankSpatialJet D U := FlankSpatialJet.ofJets
    (fun p hp => (physicalKSHeightSlope_space_contDiff_four φ hφ (ha.trans_le hp.1.1)).of_le (by decide))
    (fun n hn => (physicalKS_slope_joint_jet φ hφ n (by omega)).mono hd)
  let V := fun S (hS : S≠0) t x => physicalKSFlankSample φ hφ
    (centeredLinearizedHeightKernel (physicalFlankKernel S hS) x) t
  let flank (S : ℝ) (hS : S≠0) : FlankSpatialJet D (V S hS) :=
    FlankSpatialJet.ofJets
      (fun p hp => ((physicalKSFlankSample_spatial_jets φ hφ (physicalFlankKernel S hS)
        (physicalFlankKernel_spec S hS).1 (ha.trans_le hp.1.1) 0).1).of_le (by decide))
      (fun n _ => (physicalFlank_joint_fields_on_rect φ hφ S hS ha hab hcd).1 n)
  let L := flank R hR.ne'
  let H := flank (-R) (neg_ne_zero.mpr hR.ne')
  let m := (L.add H).scale (1/2)
  let z := ((L.sub H).scale (1/2)).scale K⁻¹
  let amp := (z.smoothMap flankAmplitudeFloor (fun p _ => (flankAmplitudeFloor_contDiff.of_le
    (show (2 : ℕ∞ω)≤(⊤ : ℕ∞) by decide)).contDiffAt)).scale K
  let A (t x : ℝ) := K*flankAmplitudeFloor (K⁻¹*((1/2)*(V R hR.ne' t x-V (-R) (neg_ne_zero.mpr hR.ne') t x)))
  have aeq (t x : ℝ) : A t x=physicalTwoFlankAmplitude φ hφ R hR K t x := by
    dsimp [A,V,physicalTwoFlankAmplitude,physicalTwoFlankHalfJump]
    congr 2
    ring
  let ai := amp.smoothMap (fun x : ℝ => x⁻¹) (fun p _ => contDiffAt_inv ℝ (show A p.1 p.2≠0 by
    rw [aeq]; exact (hK.trans_le (physicalTwoFlankAmplitude_ge φ hφ R hR hK _ _)).ne'))
  let f := flankReferenceProfile r₀ r₁
  let V₀ (t x : ℝ) := (U t x-(1/2)*(V R hR.ne' t x+V (-R) (neg_ne_zero.mpr hR.ne') t x))*(A t x)⁻¹
  let prof := ((Uj.sub m).mul ai).smoothMap f (fun p _ => ((flankReferenceProfile_contDiff r₀ r₁).of_le
    (show (2 : ℕ∞ω)≤(⊤ : ℕ∞) by decide)).contDiffAt)
  let W := physicalTwoFlankWeight φ hφ R hR K r₀ r₁
  have weq (t x : ℝ) : f (V₀ t x)=W t x := by
    dsimp only [W,physicalTwoFlankWeight,f,V₀,U,physicalTwoFlankCenter,V]
    rw [aeq]
    congr 1
    ring
  have he : (fun t x => f (V₀ t x))=W := funext fun t => funext (weq t)
  change FlankSpatialJet D W
  rw [←he]
  exact prof

/-- The actual two moving sampled flanks, the physical slope, and the
normalized logarithmic gauge have continuous spatial jets together. -/
noncomputable def reverse_joint_flank_log_jet (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) (R : ℝ) (hR : 0<R) {K : ℝ} (hK : 0<K)
    {r₀ r₁ : ℝ} (h₀ : 0≤r₀) (h₁ : r₀<r₁) (hb : 0<1-3*r₁^4/20)
    {a b c d : ℝ} (ha : 0<a) (hab : a≤b) (hcd : c≤d) :
    let W := physicalTwoFlankWeight φ hφ R hR K r₀ r₁
    FlankSpatialJet (Icc a b ×ˢ Icc c d) (fun t x => -(Real.log (W t x))/2) := by
  let W := physicalTwoFlankWeight φ hφ R hR K r₀ r₁
  let J := reverse_joint_flank_weight_jet φ hφ R hR hK r₀ r₁ ha hab hcd
  let H := (J.smoothMap Real.log (fun p _ => Real.contDiffAt_log.mpr (show W p.1 p.2≠0 by
    have z := physicalTwoFlankWeight_bounds φ hφ R hR K h₀ h₁ hb p.1 p.2
    exact (z.1.trans_le z.2.1).ne'))).scale (-1/2)
  have he : (fun t x => (-1/2)*Real.log (W t x))=fun t x => -(Real.log (W t x))/2 := by funext t x; ring
  change FlankSpatialJet _ (fun t x => -(Real.log (W t x))/2)
  rw [←he]
  exact H

end KS.Stability