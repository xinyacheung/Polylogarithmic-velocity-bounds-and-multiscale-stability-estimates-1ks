import KS.Stability.Reverse.JointGalileanActualPureBudget
import KS.Stability.Reverse.JointActualCoreShoulders
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
theorem reverse_joint_galilean_pure_matched_cell {r₀ r₁ C_U : ℝ}
    (h₀ : 0≤r₀) (h₁ : r₀<r₁) (hPos : 0<1-3*r₁^4/20) (hU₀ : 0≤C_U)
    (d η : ℝ) (hd : 0<d) (hη : 0<η) :
    ∃ m₀ B B₂ B₀ : ℝ,1≤m₀ ∧ 0≤B ∧ 0≤B₂ ∧ 0≤B₀ ∧
      ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (M c : ℝ) (hM : 1≤M),m₀≤M → 0≤c →
      ∀ {t : ℝ},0<t → ∀ (l a₁ a₂ u speed ν γ tr : ℝ),l≤a₁ → a₁≤a₂ → a₂≤u →
      let r := M^(-1/3+d)
      let hr := Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) (-1/3+d)
      let K := M^(1-c)
      1≤K →
      let C := physicalFlankReferenceCoefficients φ hφ r hr K r₀ r₁ t
      let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
      (∀ x∈Icc l u,|C.velocity x-speed|≤M) →
      (∀ x∈Icc l u,∀ y,r⁻¹*(x-y)∈Icc (1:ℝ) 2 → |C.velocity y-speed|≤M) →
      (∀ x∈Icc l u,∀ y,(-r)⁻¹*(x-y)∈Icc (1:ℝ) 2 → |C.velocity y-speed|≤M) →
      (∀ x∈Icc l u,∀ n,1≤n → n≤4 → |iteratedDeriv n C.velocity x|≤C_U*M^(1+(n:ℝ)/3)) →
      ∀ {n : ℕ} (j : Fin n → PhysicalFiniteHeightLayer φ hφ) {base width : ℝ} (_hw : 0<width)
    (_htI : ∀ i,t∈Icc (j i).a (j i).b)
    (_buf : ∀ i x,x∈Icc base (base+width) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)))
    {p dp z : CellL2} (_jet : CellZeroTraceJet p dp z)
    (χ : ℝ → ℝ) (_cχ : ContDiff ℝ 2 χ) (_compact : HasCompactSupport χ)
    (_edge : ∀ x,x=l ∨ x=u → (x≤base ∨ base+width≤x) ∨ (χ x=0 ∧ deriv χ x=0)),
    let bg := fun x => (∑ i,(j i).observe 0 0 x t) + (-(Real.log (physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t x))/2)
    let column := fun x => Real.exp (bg x)*((Real.sqrt width)⁻¹*jetRep z ((x-base)/width))
    let Y := fun x => χ x*column x
    let U := physicalKSHeightSlope φ hφ t
    let wt := fun x => deriv (fun s => physicalTwoFlankWeight φ hφ r hr K r₀ r₁ s x) t
    let b := fun x => -(Real.log (w x))/2
    let a := deriv b
    let F := fun x => Real.exp (b x)*Y x
    let m := fun x => deriv U x/2+(wt x+U x*deriv w x)/(2*w x)
    let Pure := fun x => -(deriv (deriv Y) x+(a x)^2*Y x)^2+
      (2*a x*deriv Y x+deriv a x*Y x)^2+(deriv Y x)^2-(a x*Y x)^2+m x*(Y x)^2
    let V := fun x => iteratedDeriv 4 w x+iteratedDeriv 2 w x-deriv (w*U) x-wt x
    let R := fun x => 2*C.spatialError x*(deriv F x)^2-C.pressureError x*(F x)^2/2
    let Ref := fun x => -w x*(deriv (deriv F) x)^2+
      (w x+2*iteratedDeriv 2 w x)*(deriv F x)^2-V x*(F x)^2/2-R x
    let S := fun x => (deriv (deriv Y) x+(a x)^2*Y x)^2+(2*a x*deriv Y x+deriv a x*Y x)^2+(deriv (deriv Y) x)^2
    let m₀' := min (1-3*r₁^4/20) (17/20)
    let W := 1+2*B₂*K^(2/3:ℝ)
    let P := B₀*K^(4/3:ℝ)/2
    (∀ x,x∈Icc l a₁ ∨ x∈Icc a₂ u → ∀ i, 1 ≤ i → i ≤ 4 → |iteratedDeriv i U x|≤C_U*K^(1+(i:ℝ)/3)) →
    (∫ x in a₁..a₂,Ref x)+γ*(∫ x in a₁..a₂,S x)≤-ν*(tr+(∫ x in a₁..a₂,(deriv (deriv F) x)^2)) →
    (∫ x in l..u,Pure x)+γ*(∫ x in a₁..a₂,S x)+ν*tr+
      (min ν m₀'-2*η)*(∫ x in l..u,(deriv (deriv F) x)^2)≤
      ((P+(W/2)^2/η)/m₀'+B*M^(4/3+4*c-d))*(∫ x in l..u,(Y x)^2) := by

  obtain ⟨stop,B,sp,bp,T⟩ := reverse_joint_galilean_actual_pure_budget h₀ h₁ hPos hU₀ d η hd hη
  obtain ⟨B₂,B₀,b₂,b₀,G⟩ := reverse_joint_actual_core_shoulders h₀ h₁ hPos hU₀
  refine ⟨stop,B,B₂,B₀,sp,bp,b₂,b₀,?_⟩
  intro φ hφ M c hM large hc t ht l a₁ a₂ u speed ν γ tr la ab bu r hr K K₁ C w center left right jets n j base width hw htI buf p dp z jet χ cχ compact edge
    bg column Y U wt b a F m Pure V R Ref S low W P weak core
  have lu := (la.trans ab).trans bu
  have kpos := zero_lt_one.trans_le K₁
  have hLow : 0<low := lt_min hPos (by norm_num)
  have wl (x : ℝ) : low≤w x := (physicalTwoFlankWeight_bounds φ hφ r hr K h₀ h₁ hPos t x).2.1
  have pos (x : ℝ) := hLow.trans_le (wl x)
  have cw : ContDiff ℝ 2 w := (physicalTwoFlankWeight_space_contDiff φ hφ r hr kpos r₀ r₁ ht).of_le (by decide)
  have cb : ContDiff ℝ 2 b := ((cw.log (fun x => (pos x).ne')).neg).div_const 2
  obtain ⟨cy,dz,ac,i₀,i₁,i₂,wall⟩ := reverse_joint_flank_canonical_regularity j r hr kpos h₀ h₁ hPos jet t base width ht hw htI buf
  have localized (L V : ℝ) := reverse_joint_localized_pure_test column χ L V cy (ac L V) dz i₀ i₁ i₂ cχ compact
  have cert (L V : ℝ) (order : L≤V) := reverse_joint_pure_test_regularity b Y L V order cb
    (localized L V).1 (localized L V).2.1 (localized L V).2.2.1 (localized L V).2.2.2.1
  have allQ (L V : ℝ) : IntervalIntegrable (fun x => (deriv (deriv F) x)^2) volume L V := by
    rcases le_total L V with hv|hv
    · exact (cert L V hv).2.2.2.2.1
    · exact (cert V L hv).2.2.2.2.1.symm
  obtain ⟨cf,af,ad,id,iq,v₀,v₁⟩ := cert l u lu
  obtain ⟨cy',_,_,_,zero⟩ := reverse_joint_localized_pure_test column χ l u cy (ac l u) dz i₀ i₁ i₂ cχ compact
  have ends (x : ℝ) (hx : x=l ∨ x=u) : Y x=0 ∧ deriv Y x=0 :=
    zero x ((edge x hx).imp (wall x) (fun h => h))
  have mixed : IntervalIntegrable (fun x => F x*deriv (deriv F) x) volume l u :=
    id.continuousOn_mul (cf.continuous.continuousOn (s:=uIcc l u))
  have neg := G φ hφ r hr K K₁ ht l a₁ a₂ u ν γ tr η la ab bu hη F S cf ad allQ mixed
    (v₀ l (ends l (Or.inl rfl)).1) (v₀ u (ends u (Or.inr rfl)).1) weak core
  have pure := T φ hφ M c hM large hc ht l u speed lu center left right jets j hw htI buf jet χ cχ compact edge
  have mass : (∫ x in l..u,(F x)^2)≤low⁻¹*(∫ x in l..u,(Y x)^2) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on lu ((cf.continuous.pow 2).intervalIntegrable l u) (((cy'.continuous.pow 2).intervalIntegrable l u).const_mul _)
    intro x _
    have eq : (Real.exp (b x))^2=(w x)⁻¹ := by
      rw [sq,←Real.exp_add,show b x+b x= -(Real.log (w x)) by dsimp only [b]; ring,Real.exp_neg,Real.exp_log (pos x)]
    change (Real.exp (b x)*Y x)^2≤_
    rw [mul_pow,eq]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hLow (wl x)) (sq_nonneg _)
  have pp : 0≤P := by dsimp only [P]; positivity
  have pay := mul_le_mul_of_nonneg_left mass (show 0≤P+(W/2)^2/η by positivity)
  change (∫ x in l..u,Pure x) ≤ (∫ x in l..u,Ref x)+(η*(∫ x in l..u,(deriv (deriv F) x)^2)+B*M^(4/3+4*c-d)*(∫ x in l..u,(Y x)^2)) at pure
  change (∫ x in l..u,Ref x)+γ*(∫ x in a₁..a₂,S x)+ν*tr+(min ν low-η)*(∫ x in l..u,(deriv (deriv F) x)^2)≤(P+(W/2)^2/η)*(∫ x in l..u,(F x)^2) at neg
  rw [div_eq_mul_inv (P+_) low]
  linarith only [pure,neg,pay]
end KS.Stability

