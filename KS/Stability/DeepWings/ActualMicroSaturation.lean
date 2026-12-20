import KS.Stability.PhysicalSpace.TwoFlankWeight
import KS.Stability.PhysicalSpace.FlankSpatialJets

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- Classify by the actual microscopic half jump. In the high branch,
the floor agrees with it locally, hence also for the differentiated
amplitude entering the fourth-order energy. -/
theorem actual_deep_wing_micro_saturation_split (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {t r K x A E : ℝ} (tp : 0<t) (rp : 0<r) (Kp : 0<K)
    (_Ap : 0<A) (small : E≤A/4) :
    let a := physicalTwoFlankHalfJump φ hφ r rp t
    let amp := physicalTwoFlankAmplitude φ hφ r rp K t
    |a x-A|≤E →
    (a x≤2*K ∧ A≤3*K) ∨
    (2*K<a x ∧ K≤A ∧ amp=ᶠ[𝓝 x] a ∧ ∀ n : ℕ,iteratedDeriv n amp x=iteratedDeriv n a x) := by
  intro a amp fit
  obtain ⟨hl,hu⟩:=abs_le.mp fit
  rcases le_or_gt (a x) (2*K) with low|high
  · exact Or.inl ⟨low,by linarith only [low,hl,small,Kp]⟩
  have K_A : K≤A := by linarith only [high,hu,small,Kp]
  let L := physicalFlankKernel r rp.ne'
  let R := physicalFlankKernel (-r) (neg_ne_zero.mpr rp.ne')
  have lc := (physicalKSFlankSample_spatial_jets φ hφ L (physicalFlankKernel_spec r rp.ne').1 tp 0).1.continuous
  have rc := (physicalKSFlankSample_spatial_jets φ hφ R
    (physicalFlankKernel_spec (-r) (neg_ne_zero.mpr rp.ne')).1 tp 0).1.continuous
  have aC : Continuous a := (lc.sub rc).div_const 2
  have near : ∀ᶠ y in 𝓝 x,2*K<a y :=
    aC.continuousAt.eventually (Ioi_mem_nhds high)
  have he : amp=ᶠ[𝓝 x] a := near.mono fun y hy=>by
    change K*flankAmplitudeFloor (a y/K)=a y
    rw [flankAmplitudeFloor_on_large ((le_div_iff₀ Kp).mpr hy.le)]
    field_simp
  exact Or.inr ⟨high,K_A,he,fun n=>he.iteratedDeriv_eq n⟩

end KS.Stability
