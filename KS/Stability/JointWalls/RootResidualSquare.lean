import KS.Stability.JointWalls.WholeLineCutoffSource
import KS.Stability.PhysicalSpace.LinearizedHeightCommutatorWindow
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The sum of both forcing terms as a single measurable physical
source, with one constant uniform in the mollifier and one fixed-kernel
constant. The time argument is the physical positive slab. -/
theorem IsPhysicalLinearizedHeight.root_residual_square
    (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (s T : ℝ≥0) (hs : 0<s)
    (P₀ : H1) (P : C(TimeInterval T,H1)) (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P)
    (a₀ c₀ : TimeInterval T) (ha₀ : 0<(a₀:ℝ)) (hac₀ : (a₀:ℝ)≤c₀) :
    let a := (s:ℝ)+(a₀:ℝ)
    let c := (s:ℝ)+(c₀:ℝ)
    let μ : Measure (ℝ × ℝ) := (volume.restrict (Ioc a c)).prod volume
    let u := fun t : ℝ => projIcc 0 T.val T.property (t-s)
    ∃ B : ℝ,0≤B ∧ ∀ (ρ : Schwartz) (ε : ℝ),HasCompactSupport (ρ : ℝ → ℂ) →
      (∀ y,(ρ y).im=0) → (∀ y,0≤(ρ y).re) → (∫ y,(ρ y).re)=1 → (∀ y,ε < |y| → (ρ y).re=0) →
      let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
      ∃ D : ℝ,0≤D ∧ ∀ R : ℝ,1≤R → ∃ E : ℝ × ℝ → ℝ,Integrable (fun p=>(E p)^2) μ ∧
        (∀ t∈Icc a c,∀ x,E (t,x)=physicalLinearizedHeightCutoff R x*centeredLinearizedHeightDriftError ρ (physicalKSHeightSlope φ hφ t)
          (fun y=>((h1D1 (P (u t))) y).re) x+linearizedHeightCutoffSource (physicalLinearizedHeightCutoff R)
            (V t) (physicalKSHeightSlope φ hφ t) x) ∧ (∫ p,(E p)^2 ∂μ)≤D/R^2+B*ε^2 := by
  intro a c μ u
  obtain ⟨B,hB,drift⟩ := hP.centered_kernel_commutator_window φ hφ s T P₀ P a₀ c₀ ha₀ hac₀
  refine ⟨2*B,by positivity,?_⟩
  intro ρ ε compact realρ posρ mass supp V
  obtain ⟨J,cJ,jtrue,iJ,hJ⟩ := drift ρ ε compact posρ mass supp
  obtain ⟨D,hD,cut⟩ := hP.root_cutoff_source_square φ hφ s T hs P₀ P ρ compact realρ a₀ c₀ hac₀
  refine ⟨2*D,by positivity,?_⟩
  intro R hr
  let χ := physicalLinearizedHeightCutoff R
  let τ := fun t => (s:ℝ)+(u t:ℝ)
  let tc := fun t => (projIcc a c (add_le_add (le_refl (s:ℝ)) hac₀) t:ℝ)
  let F := fun p : ℝ×ℝ => linearizedHeightCutoffSource χ (V (τ p.1)) (physicalKSHeightSlope φ hφ (tc p.1)) p.2
  obtain ⟨fmem,fprice⟩ := cut R hr
  change MemLp F 2 μ at fmem
  change (∫ p,(F p)^2 ∂μ)≤D/R^2 at fprice
  let E := fun p : ℝ×ℝ => χ p.2*J p+F p
  have em : AEStronglyMeasurable E μ := (((physicalLinearizedHeightCutoff_smooth R).continuous.comp continuous_snd).aestronglyMeasurable.mul
    cJ.aestronglyMeasurable).add fmem.aestronglyMeasurable
  have bound (p : ℝ×ℝ) : E p^2≤2*((J p)^2+(F p)^2) := by
    obtain ⟨cp,up,_⟩ := physicalLinearizedHeightCutoff_geometry (zero_lt_one.trans_le hr) p.2
    have pos : 0≤χ p.2 := cp
    have cap : χ p.2≤1 := up
    have mulSq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos cap 2) (sq_nonneg (J p))
    dsimp only [E]
    nlinarith only [sq_nonneg (χ p.2*J p-F p),mulSq]
  have fi := (memLp_two_iff_integrable_sq fmem.aestronglyMeasurable).mp fmem
  have dom : Integrable (fun p=>2*((J p)^2+(F p)^2)) μ := (iJ.add fi).const_mul 2
  have ei : Integrable (fun p=>(E p)^2) μ := dom.mono' (em.pow 2) (Eventually.of_forall (fun p=>by
    change ‖E p^2‖≤2*((J p)^2+(F p)^2)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (E p))]
    exact bound p))
  refine ⟨E,ei,?_,?_⟩
  · intro t ht x
    have et : t-s∈Icc 0 T.val := by
      exact ⟨sub_nonneg.mpr ((le_add_of_nonneg_right a₀.property.1).trans ht.1),
        sub_le_iff_le_add.mpr (ht.2.trans (by change (s:ℝ)+c₀.val≤T.val+s;rw [add_comm T.val (s:ℝ)];exact add_le_add (le_refl (s:ℝ)) c₀.property.2))⟩
    have tτ : τ t=t := by
      change (s:ℝ)+(projIcc 0 T.val T.property (t-s):ℝ)=t
      rw [projIcc_of_mem T.property et];change (s:ℝ)+(t-s)=t;ring
    have ttc : tc t=t := congrArg Subtype.val (projIcc_of_mem _ ht)
    change χ x*J (t,x)+linearizedHeightCutoffSource χ (V (τ t)) (physicalKSHeightSlope φ hφ (tc t)) x=_
    rw [jtrue t ht x,tτ,ttc]
    rfl
  · have K := integral_mono ei dom bound
    rw [integral_const_mul,integral_add iJ fi] at K
    linarith only [K,fprice,hJ,show 2*D/R^2=2*(D/R^2) by ring]
end KS.Stability