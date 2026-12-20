import KS.Stability.Reverse.JointActualCoreMixedSpend
import KS.Stability.Reverse.JointIntegratedMixedReserve
import KS.Stability.PhysicalSpace.TwoFlankJointTimeFields
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The two genuine ancestor perturbations are paid from one and the same three-square budget.
A sixteenth of the material, all the geometry and the two physical source signs survive. -/
theorem reverse_joint_actual_spent_mixed_cell {α g Q C ε : ℝ} (ha : 0<α) (hg : 0<g ∧ g<1)
    (hQ : 0≤Q) (hC : 0≤C) (hε : 0<ε) :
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
    let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
    let wt := fun x => deriv (fun s => physicalTwoFlankWeight φ hφ r hr K r₀ r₁ s x) t
    let b := fun x => -(Real.log (w x))/2
    let a := deriv b
    let S := fun x => A x+a x
    let U := physicalKSHeightSlope φ hφ t
    let q := deriv U
    let m := fun x => (wt x+U x*deriv w x)/(2*w x)
    let geo := fun x => ∑ i,(j i).θ/2*((j i).observedGeometry 0 0 t x)
    let feet := fun x => ∑ i,(j i).θ*(j i).observedFootError 0 0 (t,x)
    let Θ := ∑ i,(j i).θ
    let e := physicalKSHeightLinearTerm φ hφ t
    let Z := deriv (deriv Y)
    let pure := fun x => jointSpatialDensity (a x) (deriv a x) (q x+2*m x) (Y x) (deriv Y x) (Z x)
    let full := fun x => jointSpatialDensity (S x) (deriv S x) (2*(physicalFiniteSignedWeakPressure j 0 0 (t,x)+m x)) (Y x) (deriv Y x) (Z x)
    let adj := fun x => full x+(Θ*e x/2-feet x/2+geo x+Δ x/16)*(Y x)^2
    let W := fun x => (Z x+(a x)^2*Y x)^2+(2*a x*deriv Y x+deriv a x*Y x)^2+(Z x)^2
    (∀ x∈Icc l u,x∈Ioo base (base+width) → (a x)^2≤C*V^(2/3:ℝ)) →
    IntervalIntegrable adj volume l u ∧
    (∫ x in l..u,adj x)≤(∫ x in l..u,pure x)+ε*(∫ x in l..u,W x)+
      (1+34*D*(Q+1)^2*V^(4/3-2*α))*(∫ x in l..u,(Y x)^2) := by
  intro D
  obtain ⟨M,hm,G⟩ := reverse_joint_integrated_mixed_reserve ha hg hC hε
  obtain ⟨N,hn,H⟩ := reverse_joint_actual_core_mixed_spend ha hg hQ hε
  refine ⟨max M N,hm.trans_le (le_max_left _ _),?_⟩
  intro V₀ n φ hφ j vp stop wt len V r hr K r₀ r₁ hK h₀ h₁ hPos t base width ht hw htI ages jets buf p dp z jet l u lu χ cχ compact edge
    bg column Y A Δ w wtime b a S U q m geo feet Θ e Z pure full adj W cap
  have pos (x : ℝ) : 0<w x := by have H := physicalTwoFlankWeight_bounds φ hφ r hr K h₀ h₁ hPos t x; exact H.1.trans_le H.2.1
  have cw : ContDiff ℝ 2 w := (physicalTwoFlankWeight_space_contDiff φ hφ r hr hK r₀ r₁ ht).of_le (by decide)
  have cb : ContDiff ℝ 2 b := ((cw.log (fun x => (pos x).ne')).neg).div_const 2
  have ct : Continuous wtime := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have h := (physicalTwoFlankWeight_joint_time_field φ hφ r hr hK r₀ r₁ ht (le_refl t) (show x-1≤x+1 by linarith)).2
    have hm : MapsTo (fun z : ℝ => (t,z)) (Icc (x-1) (x+1)) (Icc t t ×ˢ Icc (x-1) (x+1)) := fun z hz => ⟨⟨le_rfl,le_rfl⟩,hz⟩
    have c := h.comp (continuous_const.prodMk continuous_id).continuousOn hm
    exact c.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have cm : Continuous m := (ct.add ((physicalKSHeightSlope_space_contDiff_four φ hφ ht).continuous.mul (cw.continuous_deriv (by decide)))).div
    (continuous_const.mul cw.continuous) (fun x => mul_ne_zero (by norm_num) (pos x).ne')
  obtain ⟨cy,dz,ac,i₀,i₁,i₂,wall⟩ := reverse_joint_flank_canonical_regularity j r hr hK h₀ h₁ hPos jet t base width ht hw htI buf
  obtain ⟨cy',_,_,iz',zero⟩ := reverse_joint_localized_pure_test column χ l u cy (ac l u) dz i₀ i₁ i₂ cχ compact
  have off x (hx : x∉Ioo base (base+width)) : Y x=0 ∧ deriv Y x=0 := by
    have v : x≤base ∨ base+width≤x := by by_contra! h; exact hx h
    exact zero x (Or.inl (wall x v))
  have zint : IntervalIntegrable (fun x => (Z x)^2) volume l u := iz'.integrable_sq.intervalIntegrable
  have R := G V₀ n φ hφ j vp ((le_max_left _ _).trans stop) wt len ht hw htI buf b m Y cb cm cy' off l u lu zint cap
  have T := H V₀ n φ hφ j vp ((le_max_right _ _).trans stop) wt len r hr hK h₀ h₁ hPos ht hw htI ages jets buf jet l u lu χ cχ compact edge
  let Sb := fun x => (Z x+(a x)^2*Y x)^2+(2*a x*deriv Y x+deriv a x*Y x)^2
  have ei : (∫ x in l..u,W x)=(∫ x in l..u,Sb x)+(∫ x in l..u,(Z x)^2) :=
    intervalIntegral.integral_add (reverse_joint_clamped_main_squares Y b l u cy' cb zint) zint
  change IntervalIntegrable adj volume l u ∧ (∫ x in l..u,adj x)≤(∫ x in l..u,pure x)+ε*(∫ x in l..u,Sb x)+
    D*(8*(∫ x in l..u,(A x*deriv Y x)^2)+2*(∫ x in l..u,(deriv A x*Y x)^2))+
    (∫ x in l..u,(Y x)^2)-(∫ x in l..u,Δ x*(Y x)^2)/16 at R
  change D*(8*(∫ x in l..u,(A x*deriv Y x)^2)+2*(∫ x in l..u,(deriv A x*Y x)^2))≤ε*(∫ x in l..u,(Z x)^2)+
    (∫ x in l..u,Δ x*(Y x)^2)/16+34*D*(Q+1)^2*V^(4/3-2*α)*(∫ x in l..u,(Y x)^2) at T
  refine ⟨R.1,?_⟩
  rw [ei]
  linarith only [R.2,T]
end KS.Stability

