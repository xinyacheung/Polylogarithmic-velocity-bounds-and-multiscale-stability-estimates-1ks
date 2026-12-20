import KS.Stability.FiniteIntervals.ProtectedHLPhysical

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology

namespace KS.Stability

/-- At an actual interior spacetime contact, the deficit is the negative
true KS linear residual. The endpoint time modulus is not substituted. -/
theorem physicalKS_finiteProtectedHL_contact_defect (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch : ℝ) (ψ : ℝ → ℝ → ℝ)
    {t x q k : ℝ} (ht : 0<t)
    (hm : IsLocalMin (fun z : ℝ × ℝ =>
      physicalKSGalileanHeight φ hφ p epoch z.1 z.2-ψ z.1 z.2) (t,x))
    (hψt : HasDerivAt (fun s => ψ s x) q t) (hψx : HasDerivAt (ψ t) k x) :
    physicalKSGalileanVelocity φ hφ p epoch t x=k ∧
      -q-k^2/2= -physicalKSHeightLinearTerm φ hφ t (x+p*(t-epoch)) := by
  have hmt : IsLocalMin (fun s => physicalKSGalileanHeight φ hφ p epoch s x-ψ s x) t :=
    hm.comp_continuous (g := fun s : ℝ => (s,x))
      (continuous_id.prodMk continuous_const).continuousAt
  have hmx : IsLocalMin (fun y => physicalKSGalileanHeight φ hφ p epoch t y-ψ t y) x :=
    hm.comp_continuous (g := fun y : ℝ => (t,y))
      (continuous_const.prodMk continuous_id).continuousAt
  have he := hmt.hasDerivAt_eq_zero
    ((hasDerivAt_physicalKSGalileanHeight_time φ hφ p epoch ht x).sub hψt)
  have hu := hmx.hasDerivAt_eq_zero
    ((hasDerivAt_physicalKSGalileanHeight_space φ hφ p epoch t x ht).sub hψx)
  have huv : physicalKSGalileanVelocity φ hφ p epoch t x=k := sub_eq_zero.mp hu
  refine ⟨huv,?_⟩
  rw [huv] at he
  linarith only [he]

/-- A minimum on the true finite rectangle supplies the required local
contact once both coordinates are strictly interior. -/
theorem physicalKS_finiteProtectedHL_finite_contact_defect (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch : ℝ) (ψ : ℝ → ℝ → ℝ)
    {a b u v t x q k : ℝ} (ha : 0<a) (ht : t∈Ioo a b) (hx : x∈Ioo u v)
    (hm : IsMinOn (fun z : ℝ × ℝ =>
      physicalKSGalileanHeight φ hφ p epoch z.1 z.2-ψ z.1 z.2)
      (Icc a b ×ˢ Icc u v) (t,x))
    (hψt : HasDerivAt (fun s => ψ s x) q t) (hψx : HasDerivAt (ψ t) k x) :
    physicalKSGalileanVelocity φ hφ p epoch t x=k ∧
      -q-k^2/2= -physicalKSHeightLinearTerm φ hφ t (x+p*(t-epoch)) := by
  exact physicalKS_finiteProtectedHL_contact_defect φ hφ p epoch ψ (ha.trans ht.1)
    (hm.isLocalMin (prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) (Icc_mem_nhds hx.1 hx.2))) hψt hψx


end KS.Stability
