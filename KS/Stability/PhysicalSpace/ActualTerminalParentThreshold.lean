import KS.Stability.FiniteIntervals.HLReentryParentCriterion
import KS.Stability.Localization.TerminalUniformThreshold
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

structure LocalParentSample where
  φ : H1
  realφ : star (h1ToL2 φ)=h1ToL2 φ
  p : ℝ
  epoch : ℝ
  center : ℝ
  ρ : ℝ
  radius : ℝ
  oldJetCap : ℝ

namespace LocalParentSample

noncomputable def velocity (z : LocalParentSample) :=
  physicalKSNormalizedVelocity z.φ z.realφ z.p z.epoch z.center z.ρ

noncomputable def antidiffusion (z : LocalParentSample) : ℝ :=
  z.ρ^2*z.radius^(3/4:ℝ)

noncomputable def terminalMass (l : ℝ) (z : LocalParentSample) : ℝ :=
  ∫ x in -(l*z.radius)..l*z.radius,(z.velocity 0 x)^2

def Protect (C : ℝ) (z : LocalParentSample) : Prop :=
  let T := z.radius^(3/2:ℝ)
  let W := C*z.radius*(1+Real.log (2+z.oldJetCap+z.radius))
  0<z.ρ ∧ 1≤z.oldJetCap ∧
  (∀ τ∈Icc (-T) 0,0<z.epoch+z.ρ^4*τ) ∧
  (∀ τ∈Icc (-T) 0,∀ y∈Icc (-W) W,(∫ x in y-z.radius..y+z.radius,(z.velocity τ x)^2)≤1) ∧
  (∀ τ∈Icc (-T) 0,∀ y∈Icc (-W) W,
    |z.velocity τ y|≤z.oldJetCap ∧ |iteratedDeriv 2 (z.velocity τ) y|≤z.oldJetCap)

end LocalParentSample

/-- Turn actual terminal mass recovery for each physical failure sequence
into before-the-background cutoffs for the single-step parent rule. -/
theorem actual_terminal_parent_contraction_threshold (C M : ℝ) (hM : 1≤M)
    (close : ∀ l : ℝ,0<l → l≤1 → ∀ seq : ℕ → LocalParentSample,
      (∀ n,LocalParentSample.Protect C (seq n)) →
      (∀ n : ℕ,(n:ℝ)≤(seq n).radius) →
      (∀ n : ℕ,(seq n).antidiffusion≤1/((n:ℝ)+1)) →
      ∃ sub : ℕ → ℕ,StrictMono sub ∧
        ∀ᶠ n in atTop,(seq (sub n)).terminalMass l≤M*l) :
    ∃ c : ℝ,0<c ∧ ∀ d : ℝ,0<d → d≤1 →
      ∃ F η : ℝ,1≤F ∧ 0<η ∧ KSLocalParentContraction C d (c*d^5) F η := by
  obtain ⟨c,cp,threshold⟩ := local_terminal_uniform_threshold
    LocalParentSample.radius LocalParentSample.antidiffusion
    LocalParentSample.terminalMass (LocalParentSample.Protect C) M hM close
  refine ⟨c,cp,?_⟩
  intro d dp d1
  obtain ⟨F,η,hF,hη,terminal⟩ := threshold (d^5) (pow_pos dp _) (pow_le_one₀ dp.le d1)
  refine ⟨F,η,hF,hη,?_⟩
  intro φ hφ p s X ρ B A rp bF a1 anti T W U past mass jets
  let z : LocalParentSample := ⟨φ,hφ,p,s,X,ρ,B,A⟩
  have P : z.Protect C := ⟨rp,a1,past,mass,jets⟩
  exact terminal z P bF anti

end KS.Stability
