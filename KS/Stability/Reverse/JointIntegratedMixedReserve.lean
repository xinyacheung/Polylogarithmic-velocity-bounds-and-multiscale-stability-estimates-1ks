import KS.Stability.Reverse.JointCoreUniformReserve
import KS.Stability.Reverse.JointProtectedCellIntegrability
import KS.Stability.Reverse.JointClampedMainSquares
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Integrate the stopped actual density with its geometric and material reserve
on this model cell. The two genuine feet stay in the same integral. -/
theorem reverse_joint_integrated_mixed_reserve {α g C ε : ℝ} (ha : 0<α) (hg : 0<g ∧ g<1)
    (cp : 0≤C) (ep : 0<ε) :
    ∃ M₀ : ℝ,1<M₀ ∧ ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ),
      1≤V₀ → M₀≤scaleAmplitude V₀ g n →
      (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+α))) →
      (∀ i,((j i).L:ℝ)≤scaleAmplitude V₀ g i.val) →
      ∀ {t l w : ℝ},0<t → 0<w → (∀ i,t∈Icc (j i).a (j i).b) →
      (∀ i x,x∈Icc l (l+w) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) →
      ∀ (b m Y : ℝ → ℝ),ContDiff ℝ 2 b → Continuous m → ContDiff ℝ 1 Y →
      (∀ x,x∉Ioo l (l+w) → Y x=0 ∧ deriv Y x=0) →
      ∀ (v z : ℝ),v≤z → IntervalIntegrable (fun x => (deriv (deriv Y) x)^2) volume v z →
      let a := deriv b
      let A := deriv (fun x => ∑ i,(j i).observe 0 0 x t)
      let S := fun x => A x+a x
      let Δ := fun x => ∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
      let G := fun x => ∑ i,(j i).θ/2*((j i).observedGeometry 0 0 t x)
      let feet := fun x => ∑ i,(j i).θ*(j i).observedFootError 0 0 (t,x)
      let Θ := ∑ i,(j i).θ
      let q := fun x => deriv (physicalKSHeightSlope φ hφ t) x
      let e := physicalKSHeightLinearTerm φ hφ t
      let Z := deriv (deriv Y)
      let rb := fun x => jointSpatialDensity (a x) (deriv a x) (q x+2*m x) (Y x) (deriv Y x) (Z x)
      let full := fun x => jointSpatialDensity (S x) (deriv S x) (2*(physicalFiniteSignedWeakPressure j 0 0 (t,x)+m x)) (Y x) (deriv Y x) (Z x)
      let adj := fun x => full x+(Θ*e x/2-feet x/2+G x+Δ x/16)*(Y x)^2
      let Sb := fun x => (Z x+(a x)^2*Y x)^2+(2*a x*deriv Y x+deriv a x*Y x)^2
      (∀ x∈Icc v z,x∈Ioo l (l+w) → (a x)^2≤C*(scaleAmplitude V₀ g n)^(2/3:ℝ)) →
      IntervalIntegrable adj volume v z ∧
      (∫ x in v..z,adj x)≤(∫ x in v..z,rb x)+ε*(∫ x in v..z,Sb x)+
        (1+ε⁻¹)*(8*(∫ x in v..z,(A x*deriv Y x)^2)+2*(∫ x in v..z,(deriv A x*Y x)^2))+
        (∫ x in v..z,(Y x)^2)-(∫ x in v..z,Δ x*(Y x)^2)/16 := by
  obtain ⟨M,hm,G⟩ := reverse_joint_core_uniform_reserve ha hg cp ep
  refine ⟨M,hm,?_⟩
  intro V₀ n φ hφ j H hn wt len t l w ht hw htI buf b m Y cb cm cy off v z vz iq a A S Δ geo feet Θ q e Z rb full adj Sb cap
  have pre := scaleAmplitude_prefix_ge H hg hn
  have θp (i : Fin (n+1)) : 0≤(j i).θ := by
    rw [wt]; exact Real.rpow_nonneg ((zero_lt_one.trans hm).le.trans (pre i.val (Nat.le_of_lt_succ i.isLt))) _
  have cq : Continuous (fun x => q x+2*m x) :=
    ((physicalKSHeightSlope_space_contDiff_four φ hφ ht).continuous_deriv (by decide)).add (continuous_const.mul cm)
  obtain ⟨ir,iA,iD,id⟩ := reverse_joint_protected_cell_integrability j ht hw htI θp buf Y b _ cy cb cq off v z iq
  let base := fun x => jointSpatialDensity (S x) (deriv S x) (q x+2*m x) (Y x) (deriv Y x) (Z x)
  change IntervalIntegrable base volume v z at ir
  have eq (x : ℝ) : adj x=base x-(3/16:ℝ)*(Δ x*(Y x)^2) := by
    have pr := physicalFiniteSignedWeakPressure_split j 0 0 (t,x) (Y x)
    simp only [zero_mul,add_zero] at pr
    change physicalFiniteSignedWeakPressure j 0 0 (t,x)*(Y x)^2=(q x/2-Θ*e x/2+feet x/2-geo x-Δ x/4)*(Y x)^2 at pr
    dsimp only [adj,full,base,jointSpatialDensity]
    linarith only [pr]
  have ia : IntervalIntegrable adj volume v z := (ir.sub (id.const_mul (3/16:ℝ))).congr_uIoo (fun x _ => (eq x).symm)
  have isb : IntervalIntegrable Sb volume v z := reverse_joint_clamped_main_squares Y b v z cy cb iq
  have ca := cb.differentiable_deriv_two.continuous
  obtain ⟨B,hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn (s:=uIcc v z) cb.deriv'.continuous_deriv_one.continuousOn
  have ib : IntervalIntegrable rb volume v z := reverse_joint_local_density_integrable a _ Y v z ca cq cy iq B (by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=uIoc v z) measurableSet_Ioc] with x hx
    exact hB x (mem_Icc_of_Ioc hx))
  let D := 1+ε⁻¹
  have iy := (cy.continuous.pow 2).intervalIntegrable (μ:=volume) v z
  let mix := fun x => 8*(A x*deriv Y x)^2+2*(deriv A x*Y x)^2
  have im : IntervalIntegrable mix volume v z := (iA.const_mul 8).add (iD.const_mul 2)
  let maj := fun x => rb x+ε*Sb x+D*mix x+(Y x)^2-Δ x*(Y x)^2/16
  have imaj : IntervalIntegrable maj volume v z := ((((ib.add (isb.const_mul ε)).add (im.const_mul D)).add iy).sub (id.div_const 16))
  have pt := G V₀ n φ hφ j H hn wt len ht hw htI buf b m Y cb
  have rel : ∀ᵐ x ∂volume.restrict (Ioc v z),adj x≤maj x := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [pt] with x hx mem
    by_cases wall : x∈Ioo l (l+w)
    · have h := hx wall (cap x (mem_Icc_of_Ioc mem) wall)
      change full x≤rb x+ε*Sb x+D*(8*(A x)^2*(deriv Y x)^2+2*(deriv A x)^2*(Y x)^2)+
        (-Δ x/8+1-Θ*e x/2+feet x/2-geo x)*(Y x)^2 at h
      dsimp only [adj,maj,mix]; linarith only [h]
    · have yy := off x wall
      simp only [adj,maj,full,rb,mix,Sb,jointSpatialDensity,yy.1,yy.2,mul_zero,add_zero,zero_pow (by decide : (2:ℕ)≠0),sub_zero,zero_div]
      nlinarith only [mul_nonneg ep.le (sq_nonneg (Z x))]
  have ans : (∫ x in v..z,adj x)≤∫ x in v..z,maj x := by
    rw [intervalIntegral.integral_of_le vz,intervalIntegral.integral_of_le vz]
    exact integral_mono_ae ia.1 imaj.1 rel
  refine ⟨ia,?_⟩
  have add₁ := ib.add (isb.const_mul ε)
  have add₂ := add₁.add (im.const_mul D)
  have split : (∫ x in v..z,maj x) = _ := intervalIntegral.integral_sub (add₂.add iy) (id.div_const 16)
  have plus₂ : (∫ x in v..z,rb x+ε*Sb x+D*mix x+(Y x)^2) = _ := intervalIntegral.integral_add add₂ iy
  have plus₁ : (∫ x in v..z,rb x+ε*Sb x+D*mix x) = _ := intervalIntegral.integral_add add₁ (im.const_mul D)
  have plus₀ : (∫ x in v..z,rb x+ε*Sb x) = _ := intervalIntegral.integral_add ib (isb.const_mul ε)
  have mx : (∫ x in v..z,mix x) = _ := intervalIntegral.integral_add (iA.const_mul 8) (iD.const_mul 2)
  apply ans.trans_eq
  calc
    _ = _ := split
    _ = _ := congrArg (fun h => h - _) plus₂
    _ = _ := congrArg (fun h => h + _ - _) plus₁
    _ = _ := congrArg (fun h => h + _ + _ - _) plus₀
    _ = _ := by simp only [intervalIntegral.integral_const_mul,intervalIntegral.integral_div,mx,D]
end KS.Stability


