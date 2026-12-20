import KS.Stability.Reverse.JointGalileanPureMatchedCell
import KS.Stability.Reverse.JointOuterGaugeSquares
import KS.Stability.Reverse.JointWeakShoulderWeights
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
theorem reverse_joint_galilean_full_square_cell {r₀ r₁ C_U : ℝ}
    (h₀ : 0≤r₀) (h₁ : r₀<r₁) (hPos : 0<1-3*r₁^4/20) (hU₀ : 0≤C_U)
    (d η : ℝ) (hd : 0<d) (hη : 0<η) :
    ∃ m₀ B B₂ B₀ B₄ J₀ : ℝ,1≤m₀ ∧ 0≤B ∧ 0≤B₂ ∧ 0≤B₀ ∧ 0≤B₄ ∧ 1≤J₀ ∧
      ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (M c : ℝ) (hM : 1≤M),m₀≤M → 0≤c →
      ∀ {t : ℝ},0<t → ∀ (l a₁ a₂ u speed ν γ tr : ℝ),l≤a₁ → a₁≤a₂ → a₂≤u →
      let r := M^(-1/3+d)
      let hr := Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) (-1/3+d)
      let K := M^(1-c)
      1≤K → 0≤γ → J₀*(M/K*r⁻¹/K^(1/3:ℝ))≤1 →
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
    (∫ x in l..u,Pure x)+γ*(∫ x in l..u,S x)+ν*tr+
      (min ν m₀'-2*η-7*γ)*(∫ x in l..u,(deriv (deriv F) x)^2)≤
      ((P+(W/2)^2/η+γ*(B₄*K^(4/3:ℝ)+(B₄*K^(2/3:ℝ)/2)^2))/m₀'+B*M^(4/3+4*c-d))*(∫ x in l..u,(Y x)^2) := by

  obtain ⟨stop,B,B₂,B₀,sp,bp,b₂,b₀,cell⟩ := reverse_joint_galilean_pure_matched_cell h₀ h₁ hPos hU₀ d η hd hη
  obtain ⟨Bw,J₀,bw,jp,sw⟩ := reverse_joint_weak_shoulder_weights h₀ h₁ hPos hU₀
  refine ⟨stop,B,B₂,B₀,Bw,J₀,sp,bp,b₂,b₀,bw,jp,?_⟩
  intro φ hφ M c hM large hc t ht l a₁ a₂ u speed ν γ tr la ab bu r hr K K₁ γp sample C w center left right jets n j base width hw htI buf p dp z jet χ cχ compact edge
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
  obtain ⟨cy',_,dz',_,zero⟩ := reverse_joint_localized_pure_test column χ l u cy (ac l u) dz i₀ i₁ i₂ cχ compact
  have ends (x : ℝ) (hx : x=l ∨ x=u) : Y x=0 ∧ deriv Y x=0 :=
    zero x ((edge x hx).imp (wall x) (fun h => h))
  have mixed : IntervalIntegrable (fun x => F x*deriv (deriv F) x) volume l u :=
    id.continuousOn_mul (cf.continuous.continuousOn (s:=uIcc l u))
  have bound := cell φ hφ M c hM large hc ht l a₁ a₂ u speed ν γ tr la ab bu K₁ center left right jets j hw htI buf jet χ cχ compact edge weak core
  let k := K^(1/3:ℝ)
  have kp : 0<k := Real.rpow_pos_of_pos kpos _
  have kpowers (n : ℕ) : k^n=K^((n:ℝ)/3) := by
    dsimp only [k]; rw [←Real.rpow_natCast (K^(1/3:ℝ)) n,←Real.rpow_mul kpos.le]
    congr 1; ring
  have Kcap : K≤M := by
    change M^(1-c)≤M
    nth_rw 2 [←Real.rpow_one M]; exact Real.rpow_le_rpow_of_exponent_le hM (by linarith)
  have shoulder x (hx : x∈Icc l a₁ ∨ x∈Icc a₂ u) :
      146*(a x)^4+36*(deriv a x)^2≤Bw*K^(4/3:ℝ) ∧ 72*(a x)^2≤Bw*K^(2/3:ℝ) := by
    have mem : x∈Icc l u := hx.elim (fun h => ⟨h.1,h.2.trans (ab.trans bu)⟩) (fun h => ⟨(la.trans ab).trans h.1,h.2⟩)
    have wd (i : ℕ) (hi : 1 ≤ i) (h4 : i ≤ 4) : |iteratedDeriv i U x|≤C_U*K*k^i := by
      have g := weak x hx i hi h4
      rw [Real.rpow_add kpos,Real.rpow_one,←kpowers i] at g
      simpa only [mul_assoc] using g
    have z := sw φ hφ r K M k speed hr kpos Kcap kp ht x (left x mem) (right x mem) wd sample
    simpa only [kpowers,Nat.cast_ofNat] using z
  have dd : ∀ᵐ x ∂volume,DifferentiableAt ℝ (deriv F) x := by
    filter_upwards [dz'] with x hx
    simpa only [one_mul] using (derivative2_exp_weight_mul 1 x (cb.differentiable (by decide)) (cy'.differentiable (by decide)) (cb.differentiable_deriv_two x) hx).differentiableAt
  have ub (x : ℝ) : (Real.exp (-b x))^2≤1 := by
    rw [sq,←Real.exp_add,show -b x+ -b x=Real.log (w x) by dsimp only [b]; ring,Real.exp_log (pos x)]
    exact (physicalTwoFlankWeight_bounds φ hφ r hr K h₀ h₁ hPos t x).2.2
  have extY : (fun x => Real.exp (-b x)*F x)=Y := by
    funext x; change Real.exp (-b x)*(Real.exp (b x)*Y x)=_
    rw [←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  let W₂ := Bw*K^(2/3:ℝ)
  let W₄ := Bw*K^(4/3:ℝ)
  have w₂ : 0≤W₂ := by dsimp only [W₂]; positivity
  have w₄ : 0≤W₄ := by dsimp only [W₄]; positivity
  have out := reverse_joint_outer_gauge_squares b F la ab bu w₄ w₂ (show (0:ℝ)<1 by norm_num) cb cf dd ub ad allQ mixed
    (v₀ l (ends l (Or.inl rfl)).1) (v₀ u (ends u (Or.inr rfl)).1) shoulder
  dsimp only at out
  rw [extY] at out
  have eid (x : ℝ) : Real.exp (-b x)*F x=Y x := congrFun extY x
  simp only [eid,div_one,show (6:ℝ)+1=7 by norm_num] at out
  change (∫ x in l..u,S x)-(∫ x in a₁..a₂,S x)≤7*(∫ x in l..u,(deriv (deriv F) x)^2)+(W₄+(W₂/2)^2)*(∫ x in l..u,(F x)^2) at out
  have mass : (∫ x in l..u,(F x)^2)≤low⁻¹*(∫ x in l..u,(Y x)^2) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on lu ((cf.continuous.pow 2).intervalIntegrable l u) (((cy'.continuous.pow 2).intervalIntegrable l u).const_mul _)
    intro x _
    have eq : (Real.exp (b x))^2=(w x)⁻¹ := by
      rw [sq,←Real.exp_add,show b x+b x= -(Real.log (w x)) by dsimp only [b]; ring,Real.exp_neg,Real.exp_log (pos x)]
    change (Real.exp (b x)*Y x)^2≤_
    rw [mul_pow,eq]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hLow (wl x)) (sq_nonneg _)
  have op : 0≤W₄+(W₂/2)^2 := add_nonneg w₄ (sq_nonneg _)
  have spend := (mul_le_mul_of_nonneg_left out γp)
  have pay := mul_le_mul_of_nonneg_left mass (mul_nonneg γp op)
  change (∫ x in l..u,Pure x)+γ*(∫ x in a₁..a₂,S x)+ν*tr+(min ν low-2*η)*(∫ x in l..u,(deriv (deriv F) x)^2) ≤ ((P+(W/2)^2/η)/low+B*M^(4/3+4*c-d))*(∫ x in l..u,(Y x)^2) at bound
  change _≤((P+(W/2)^2/η+γ*(W₄+(W₂/2)^2))/low+B*M^(4/3+4*c-d))*(∫ x in l..u,(Y x)^2)
  rw [div_eq_mul_inv (P+_+_) low]
  rw [div_eq_mul_inv (P+_) low] at bound
  linarith only [bound,spend,pay]
end KS.Stability

