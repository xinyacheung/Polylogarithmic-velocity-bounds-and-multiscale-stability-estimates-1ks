import KS.Stability.Localization.HeightPhysicalAscoli
import KS.Stability.Localization.PhysicalFourthCompactness
import KS.Stability.Localization.HeightPhysicalOscillation
open Set MeasureTheory SchwartzMap Filter
open scoped ENNReal NNReal BoundedContinuousFunction Topology
namespace KS.Stability
/-- Uniform height and strong velocity on one subsequence, with an
oscillation constant set before the sequence. -/
theorem local_joint_height_velocity_compactness (M : ℝ) (hM : 0≤M) :
    ∃ O : ℝ,0<O ∧ ∀ (φ : ℕ → H1) (realφ : ∀ n,star (h1ToL2 (φ n))=h1ToL2 (φ n))
    (p epoch x₀ r L : ℕ → ℝ) (a b : ℝ),a≤b → b-a≤1 →
    (∀ n,0<L n) → (∀ n t,t∈Icc a b → 0<epoch n+(r n)^4*(L n*t)) →
    (∀ n,|((L n)^3)⁻¹|≤1) → (∀ n,|(r n)^2/L n|≤1) →
    let U := fun n => finiteProtectedHLSlowVelocity (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    let H := fun n => finiteProtectedHLSlowHeight (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (-(1/2):ℝ) (1/2)))
    let Z := Icc a b × Icc (-(1/2):ℝ) (1/2)
    (∀ n t,t∈Icc a b → (∫ y in (-1:ℝ)..1,(U n t y)^2)≤M) →
    (∀ ε : ℝ,0<ε → ∃ l : ℝ,0<l ∧ 2*l<1/2 ∧ ∀ᶠ n in atTop,∀ h∈Icc l (2*l),
      (∫ t in a..b,∫ x in (-(1/2):ℝ)..1/2,(U n t (x+h)-U n t x)^4)≤ε^4/2) →
    ∃ (F : Z →ᵇ ℝ) (w : Lp ℝ 4 μ) (sub : ℕ→ℕ),StrictMono sub ∧ (∀ z,|F z|≤O) ∧
      TendstoUniformly (fun n (z : Z) => H (sub n) z.1.val z.2.val-H (sub n) a 0) F atTop ∧
      Tendsto (fun n => ∫ z,(U (sub n) z.1 z.2-w z)^4 ∂μ) atTop (𝓝 0) := by
  obtain ⟨O,op,osc⟩ := local_height_physical_oscillation M hM
  refine ⟨O,op,?_⟩
  intro φ realφ p epoch x₀ r L a b ab short lp pos nv et U H μ Z mass shift
  obtain ⟨w,sub,hs,con⟩ := local_physical_fourth_compactness φ realφ p epoch x₀ r L a b M ab hM lp pos nv et mass shift
  obtain ⟨F,j,hj,Fj⟩ := local_height_physical_ascoli (φ ∘ sub) (fun n => realφ (sub n))
    (p ∘ sub) (epoch ∘ sub) (x₀ ∘ sub) (r ∘ sub) (L ∘ sub) a b M ab hM
    (fun n => lp (sub n)) (fun n => pos (sub n)) (fun n => nv (sub n)) (fun n => et (sub n)) (fun n => mass (sub n))
  refine ⟨F,w,sub ∘ j,hs.comp hj,?_,Fj,con.comp hj.tendsto_atTop⟩
  intro z
  apply le_of_tendsto' ((Fj.tendsto_at z).abs)
  intro n
  exact osc (φ (sub (j n))) (realφ _) (p _) (epoch _) (x₀ _) (r _) (L _) a b (lp _) ab short
    (pos _) (nv _) (et _) (mass _) z.1.val z.1.property z.2.val z.2.property
end KS.Stability