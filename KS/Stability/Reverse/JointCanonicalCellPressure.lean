import KS.Stability.Reverse.JointSupportedCellPressure
import KS.Stability.Reverse.JointLocalizedPureTest
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal
namespace KS.Stability

/-- On the actual localized column the stopped source and the actual feet
can be removed while keeping the ancestor geometry and curvature visible. -/
theorem reverse_joint_canonical_cell_pressure {α g κ σ : ℝ} (ha : 0<α) (hg : 0<g ∧ g<1)
    (hκ : 2*κ<α) (hE : 0<4/3-α-2*κ) (sp : 0<σ) (s₁ : σ≤1) :
    ∃ stop : ℝ,1<stop ∧ ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ),1≤V₀ → stop≤scaleAmplitude V₀ g n →
      (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+α))) →
      (∀ i,((j i).L:ℝ)≤scaleAmplitude V₀ g i.val) →
      ∀ (r : ℝ) (hr : 0<r) {K r₀ r₁ t base width : ℝ},0<K → 0≤r₀ → r₀<r₁ → 0<1-3*r₁^4/20 → 0<t → 0<width →
      ∀ (_htI : ∀ i,t∈Icc (j i).a (j i).b)
      (_buf : ∀ i x,x∈Icc base (base+width) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)))
      {p dp z : CellL2} (_jet : CellZeroTraceJet p dp z) (χ : ℝ → ℝ),ContDiff ℝ 2 χ → HasCompactSupport χ →
      let V := scaleAmplitude V₀ g n
      let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
      let b := fun x => -(Real.log (w x))/2
      let bg := fun x => (∑ i,(j i).observe 0 0 x t)+b x
      let col := fun x => Real.exp (bg x)*((Real.sqrt width)⁻¹*jetRep z ((x-base)/width))
      let Y := fun x => χ x*col x
      let Θ := ∑ i,(j i).θ
      let e := physicalKSHeightLinearTerm φ hφ t
      let feet := fun x => ∑ i,(j i).θ*(j i).observedFootError 0 0 (t,x)
      ∀ (l u E : ℝ),l≤u → 0≤E → tsupport Y⊆Icc l u →
      (∀ x∈Ioo base (base+width),∃ p,ProtectedActualFootPast φ hφ p t x V) →
      (∀ x∈Ioo base (base+width),∀ i,
        let off := x-(j i).speed*(t-(j i).epoch)
        |e ((j i).finiteLeft t off+(j i).speed*(t-(j i).epoch))|≤E ∧
        |e ((j i).finiteRight t off+(j i).speed*(t-(j i).epoch))|≤E) →
      ∀ (adj raw : ℝ → ℝ), IntervalIntegrable adj volume l u →
      (∀ x,raw x=adj x+(-(Θ/2)*e x+feet x/2)*(Y x)^2) →
      IntervalIntegrable raw volume l u ∧ (∫ x in l..u,raw x)≤(∫ x in l..u,adj x)+
        (σ/16)*(∫ x in l..u,(deriv (deriv Y) x)^2)+(V^(4/3-α-2*κ)/256+E*V^(-2/3-α))*(∫ x in l..u,(Y x)^2) := by
  obtain ⟨m,hm,C⟩ := reverse_joint_supported_cell_pressure ha hg hκ hE sp s₁
  refine ⟨m,hm,?_⟩
  intro V₀ n φ hφ j vp mv θ cap r hr K r₀ r₁ t base width kp h₀ h₁ hPos ht hw htI buf p dp z jet χ cχ compact V w b bg col Y Θ e feet l u E lu ep loc past far adj raw Ia eq
  obtain ⟨cy,dz,ac,i₀,i₁,i₂,wall⟩ := reverse_joint_flank_canonical_regularity j r hr kp h₀ h₁ hPos jet t base width ht hw htI buf
  have P (v z : ℝ) := reverse_joint_localized_pure_test col χ v z cy (ac v z) dz i₀ i₁ i₂ cχ compact
  obtain ⟨cy',_,dz',iz',zero⟩ := P l u
  have off x (hx : x∉Ioo base (base+width)) : Y x=0 ∧ deriv Y x=0 := by
    have v : x≤base ∨ base+width≤x := by by_contra! h; exact hx h
    exact zero x (Or.inl (wall x v))
  have D : HasCompactSupport Y := compact.mul_right
  have q₀ : MemLp Y 2 volume := cy'.continuous.memLp_of_hasCompactSupport D
  have q₁ : MemLp (deriv Y) 2 volume := cy'.continuous_deriv_one.memLp_of_hasCompactSupport D.deriv
  have past' : ∀ᵐ x ∂volume,(Y x≠0 ∨ deriv Y x≠0) → ∃ p,ProtectedActualFootPast φ hφ p t x V := by
    apply Eventually.of_forall
    intro x h
    by_cases inside : x∈Ioo base (base+width)
    · exact past x inside
    · exact (h.elim (fun h => h (off x inside).1) (fun h => h (off x inside).2)).elim
  obtain ⟨If,pay⟩ := C V₀ n φ hφ j t base width l u E Y ht lu vp mv ep θ cap (fun x hx => (off x hx).1) loc past' far
    (cy'.differentiable (by decide)) dz' (fun _ _ => cy'.contDiffOn.absolutelyContinuousOnInterval) (fun v z => (P v z).2.1) q₀ q₁ iz'
  let F := fun x => ∑ i,(j i).θ/2*(j i).observedFootError 0 0 (t,x)
  have fEq (x : ℝ) : F x=feet x/2 := by
    dsimp only [F,feet]; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; ring
  have ce : Continuous e := by
    change Continuous ((fun p : ℝ × ℝ => physicalKSHeightLinearTerm φ hφ p.1 p.2) ∘ (fun x : ℝ => (t,x)))
    exact (physicalKSHeightLinearTerm_continuousOn_positive φ hφ).comp_continuous (f := fun x : ℝ => (t,x))
      (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩)
  let src := fun x => e x*(Y x)^2
  have Ie : IntervalIntegrable src volume l u := (ce.mul (cy'.continuous.pow 2)).intervalIntegrable l u
  let foot := fun x => F x*(Y x)^2
  have ir : IntervalIntegrable foot volume l u := If
  have eq' (x : ℝ) : raw x=adj x+(-(Θ/2))*src x+foot x := by rw [eq x]; dsimp only [src,foot]; rw [fEq]; ring
  have pr : (∫ x in l..u,raw x)=(∫ x in l..u,adj x)+(-(Θ/2))*(∫ x in l..u,src x)+(∫ x in l..u,foot x) := by
    simp_rw [eq']
    rw [intervalIntegral.integral_add (Ia.add (Ie.const_mul _)) ir,intervalIntegral.integral_add Ia (Ie.const_mul _),intervalIntegral.integral_const_mul]
  change -(Θ/2)*(∫ x in l..u,src x)+(∫ x in l..u,foot x)≤_ at pay
  refine ⟨((Ia.add (Ie.const_mul (-(Θ/2)))).add ir).congr_uIoo (fun x _ => (eq' x).symm),?_⟩
  rw [pr]; linarith only [pay]
end KS.Stability
