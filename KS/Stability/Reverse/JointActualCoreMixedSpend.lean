import KS.Stability.Reverse.JointActualMixedFlux
import KS.Stability.Reverse.JointProtectedMixedIntegral
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The actual mixed gradient term from the strong-core comparison is paid on its own
model cell, charging only ε times the same cut-column curvature. -/
theorem reverse_joint_actual_core_mixed_spend {α g Q ε : ℝ} (ha : 0<α) (hg : 0<g ∧ g<1)
    (hQ : 0≤Q) (hε : 0<ε) :
    let D := 1+ε⁻¹
    ∃ M₀ : ℝ,1<M₀ ∧ ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ),
      1≤V₀ → M₀≤scaleAmplitude V₀ g n →
      (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+α))) →
      (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) →
      let V := scaleAmplitude V₀ g n
      ∀    (r : ℝ) (hr : 0<r) {K r₀ r₁ : ℝ} (_hK : 0<K)
    (_h₀ : 0≤r₀) (_h₁ : r₀<r₁) (_hPos : 0<1-3*r₁^4/20)
    {t base width : ℝ} (_ht : 0<t) (_hw : 0<width)
    (_htI : ∀ i,t∈Icc (j i).a (j i).b)
    (_ages : ∀ i,1≤(j i).age)
    (_jets : ∀ x∈Ioo base (base+width),|deriv (physicalKSHeightSlope φ hφ t) (x+0*(t-0))|≤Q*V^(4/3:ℝ))
    (_buf : ∀ i x,x∈Icc base (base+width) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)))
    {p dp z : CellL2} (_jet : CellZeroTraceJet p dp z)
    (l u : ℝ) (_lu : l≤u) (χ : ℝ → ℝ) (_cχ : ContDiff ℝ 2 χ) (_compact : HasCompactSupport χ)
    (_edge : ∀ x,x=l ∨ x=u → (x≤base ∨ base+width≤x) ∨ (χ x=0 ∧ deriv χ x=0)),
    let bg := fun x => (∑ i,(j i).observe 0 0 x t) + (-(Real.log (physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t x))/2)
    let column := fun x => Real.exp (bg x)*((Real.sqrt width)⁻¹*jetRep z ((x-base)/width))
    let Y := fun x => χ x*column x
    let A := deriv (fun x => ∑ i,(j i).observe 0 0 x t)
    let Δ := fun x => ∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
    D*(8*(∫ x in l..u,(A x*deriv Y x)^2)+2*(∫ x in l..u,(deriv A x*Y x)^2)) ≤
      ε*(∫ x in l..u,(deriv (deriv Y) x)^2)+(∫ x in l..u,Δ x*(Y x)^2)/16+
        34*D*(Q+1)^2*V^(4/3-2*α)*(∫ x in l..u,(Y x)^2) := by
  intro D
  have Dp : 0<D := by dsimp only [D]; positivity
  let τ := ε/(8*D)
  have tp : 0<τ := div_pos hε (by positivity)
  have p := reverse_joint_protected_mixed_integral ha hg (C₄:=8*D*τ⁻¹) (C₂:=34*D)
    (by positivity) (by positivity) hQ
  obtain ⟨M,hm,G⟩ := p
  refine ⟨M,hm,?_⟩
  intro V₀ n φ hφ j H hn wt len V r hr K r₀ r₁ hK h₀ h₁ hPos t base width ht hw htI ages jets buf p dp z jet l u lu χ cχ compact edge bg column Y A Δ
  have F := reverse_joint_actual_mixed_flux j r hr hK h₀ h₁ hPos ht hw htI buf jet tp l u lu χ cχ compact edge
  obtain ⟨cy,_,_,_,_,_,wall⟩ := reverse_joint_flank_canonical_regularity j r hr hK h₀ h₁ hPos jet t base width ht hw htI buf
  have cont : Continuous Y := cχ.continuous.mul cy.continuous
  have off (x : ℝ) (hx : x∉Ioo base (base+width)) : Y x=0 := by
    have outside : x≤base ∨ base+width≤x := by by_contra! h; exact hx h
    exact mul_eq_zero_of_right _ (wall x outside).1
  have B := G V₀ n φ hφ j H hn wt len ht (le_add_of_nonneg_right hw.le) htI buf ages jets Y cont off l u lu
  change (∫ x in l..u,(A x*deriv Y x)^2) ≤ τ*(∫ x in l..u,(deriv (deriv Y) x)^2)+
    τ⁻¹*(∫ x in l..u,(A x^2*Y x)^2)+4*(∫ x in l..u,(deriv A x*Y x)^2) at F
  change (8*D*τ⁻¹)*(∫ x in l..u,(A x^2*Y x)^2)+(34*D)*(∫ x in l..u,(deriv A x*Y x)^2)≤
    (∫ x in l..u,Δ x*(Y x)^2)/16+(34*D)*(Q+1)^2*V^(4/3-2*α)*(∫ x in l..u,(Y x)^2) at B
  have e : ε=8*D*τ := by dsimp only [τ]; field_simp
  rw [e]
  linarith only [B,mul_le_mul_of_nonneg_left F (by positivity : 0≤8*D)]
end KS.Stability
