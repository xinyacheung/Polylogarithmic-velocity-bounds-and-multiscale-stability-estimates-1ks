import KS.Stability.SeparatedScales.ReceiverMiddle
import KS.Stability.SeparatedScales.ReceiverStrongSlope
import KS.Stability.Reverse.JointActualDeepMatchedCell
import KS.Stability.FiniteIntervals.HLUniformAncestorFootSource
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- The full ancestral physical energy of one strong patch from the same
true history, outer R-wall and clamped column. Only the inner spectral
reserve, the actual fit and the outer shoulder jet bounds enter. -/
theorem separated_scale_receiver_strong_joint {κ D α c d ε η Bfit Cfit : ℝ}
    (hk : 0<κ) (hk1 : κ≤1) (D1 : 1≤D) (budget : 4+κ<D*(κ/2000))
    (ha : 0<α) (hκ : 2*κ<α) (hEx : 0<4/3-α-2*κ)
    (wg : α+2*κ<4*c/3) (fg : α+2*κ+4*c<d) (hc : 0≤c) (c1 : c≤1) (d1 : d≤1/3)
    (Epos : 0<ε) (ηp : 0<η) (bp : 1≤Bfit) (cfp : 0≤Cfit)
    (loss : α+2*κ=3/10000000000+2/10000000000) :
    ∃ floor : ℝ,1≤floor ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (V₀ : ℝ) (n : ℕ),let amps:=scaleAmplitude V₀ (κ/2000)
    let M:=amps n
    1≤V₀ → floor≤M → ∀ recv : (i : Fin (n+1))→HLProtectedReceiver φ hφ (amps i.val) D α,
    let j:=fun i=>(recv i).layer
    ∀ t base width : ℝ,0<width → (∀ i,t∈Icc (recv i).start (recv i).finish) →
    (∀ i x,x∈Icc base (base+width) → |x-(recv i).center t|≤3*(recv i).width) →
    ∀ l a₁ a₂ u ν tr : ℝ,l≤a₁ → a₁≤a₂ → a₂≤u → (∀ x∈Icc l u,|x-base|≤M^D*M) →
    let r:=M^(-1/3+d)
    ∀ hr : 0<r, let K:=M^(1-c)
    let r₀ : ℝ:=31/25
    let r₁ : ℝ:=5/4
    let C:=physicalFlankReferenceCoefficients φ hφ r hr K r₀ r₁ t
    let w:=physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
    ∀ {p dp z : CellL2} (_jet : CellZeroTraceJet p dp z)
    (χ : ℝ→ℝ) (_cχ : ContDiff ℝ 2 χ) (_compact : HasCompactSupport χ)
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
    let _Pure := fun x => -(deriv (deriv Y) x+(a x)^2*Y x)^2+
      (2*a x*deriv Y x+deriv a x*Y x)^2+(deriv Y x)^2-(a x*Y x)^2+m x*(Y x)^2
    let V := fun x => iteratedDeriv 4 w x+iteratedDeriv 2 w x-deriv (w*U) x-wt x
    let R := fun x => 2*C.spatialError x*(deriv F x)^2-C.pressureError x*(F x)^2/2
    let Ref := fun x => -w x*(deriv (deriv F) x)^2+
      (w x+2*iteratedDeriv 2 w x)*(deriv F x)^2-V x*(F x)^2/2-R x
    let S := fun x => (deriv (deriv Y) x+(a x)^2*Y x)^2+(2*a x*deriv Y x+deriv a x*Y x)^2+(deriv (deriv Y) x)^2
    let m₀' := min (1-3*r₁^4/20) (17/20)
    let A := deriv (fun x => ∑ i,(j i).observe 0 0 x t)
    let σ := fun x => A x+a x
    let Δ := fun x => ∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
    let geo := fun x => ∑ i,(j i).θ/2*((j i).observedGeometry 0 0 t x)
    let feet := fun x => ∑ i,(j i).θ*(j i).observedFootError 0 0 (t,x)
    let Θ := ∑ i,(j i).θ
    let e := physicalKSHeightLinearTerm φ hφ t
    let mat := fun x => (wt x+U x*deriv w x)/(2*w x)
    let full := fun x => jointSpatialDensity (σ x) (deriv σ x) (2*(physicalFiniteSignedWeakPressure j 0 0 (t,x)+mat x)) (Y x) (deriv Y x) (deriv (deriv Y) x)
    let _adj := fun x => full x+(Θ*e x/2-feet x/2+geo x+Δ x/16)*(Y x)^2
    (∀ x∈Icc a₁ a₂,x∈Ioo base (base+width) →
      ∃ k δ ηfit mₛ s : ℝ,∃ ref : ℕ→ℝ,0<k ∧ K≤k^3 ∧ k^3≤M ∧ 0≤δ ∧ δ≤1 ∧ ηfit≤1/2 ∧
        |physicalTwoFlankAmplitude φ hφ r hr K t x/k^3-1|≤ηfit ∧
        |(physicalTwoFlankCenter φ hφ r hr t x-mₛ)/k^3|≤ηfit ∧
        |(U x-mₛ)/k^3-s|≤δ ∧ |s|≤Bfit ∧
        (∀ (i:ℕ), 1 ≤ i → i ≤ 4 → |iteratedDeriv i U x/(k^3*k^i)-ref i|≤δ) ∧
        ∀ (i:ℕ), 1 ≤ i → i ≤ 4 → |ref i|≤Bfit) →
    (∀ x,x∈Icc l a₁ ∨ x∈Icc a₂ u → ∀ i, 1 ≤ i → i ≤ 4 → |iteratedDeriv i U x|≤Cfit*K^(1+(i:ℝ)/3)) →
    (∫ x in a₁..a₂,Ref x)+(2*ε)*(∫ x in a₁..a₂,S x)≤-ν*(tr+(∫ x in a₁..a₂,(deriv (deriv F) x)^2)) →
    let _raw := fun x => full x+(geo x+Δ x/16)*(Y x)^2
    tsupport Y⊆Icc l u →
    (∀ x∈Icc l u,Y x≠0 → (j (Fin.last n)).age*M^(2-κ)/2≤(j (Fin.last n)).bareObservation 0 0 t x) →
    let G₀ := fun x => (j (Fin.last n)).θ/2*((j (Fin.last n)).observedGeometry 0 0 t x)
    let rem := fun x => full x+(geo x-G₀ x+Δ x/16)*(Y x)^2
    IntervalIntegrable rem volume l u ∧
    (∫ x in l..u,rem x)+(ε/2)*(∫ x in l..u,S x)+ν*tr+
      (min ν m₀'-2*η-14*ε)*(∫ x in l..u,(deriv (deriv F) x)^2)≤
      -(M^(4/3-α-2*κ)/128)*(∫ x in l..u,(Y x)^2) := by
  let g:=κ/2000
  have hg : 0<g ∧ g<1:=⟨by dsimp only [g];positivity,by dsimp only [g];linarith only [hk1]⟩
  have sp : 4*c/3<d:=by linarith only [fg,hc,ha,hk]
  have time : c+(3/10000000000+2/10000000000:ℝ)<d:=by linarith only [fg,loss,hc]
  have dd : 0<d:=by linarith only [sp,hc]
  obtain ⟨Cg,cg,slope⟩:=separated_scale_receiver_strong_slope Bfit bp hc c1 sp d1
  obtain ⟨Cb,cb,cover⟩:=separated_scale_receiver_strong_outer_room
  obtain ⟨E,ep,feet⟩:=finite_HL_uniform_ancestor_foot_source hk hk1 D1 budget
  let Cu:=max Cb Cfit
  have cu : 0≤Cu:=cfp.trans (le_max_right ..)
  obtain ⟨floor,B,B₂,B₀,B₄,J,f1,_,_,_,_,jp,core⟩:=reverse_joint_actual_deep_matched_cell
    ha hg hκ hEx wg fg hc c1 ep (zero_le_one.trans cb) cg Epos
    (by norm_num : (0:ℝ)≤31/25) (by norm_num : (31/25:ℝ)<5/4) (by norm_num) cu η dd ηp
  obtain ⟨cutS,readyS⟩:=eventually_atTop.1 slope
  obtain ⟨cutM,readyM⟩:=eventually_atTop.1 (separated_scale_receiver_middle Cfit cfp hc c1 (loss ▸ wg) sp time d1)
  have scale : ∀ᶠ X : ℝ in atTop,X^(-(d-4*c/3))<1/J:=(tendsto_rpow_neg_atTop (sub_pos.mpr sp)).eventually_lt_const (by positivity)
  obtain ⟨cutD,readyD⟩:=eventually_atTop.1 scale
  refine ⟨max floor (max cutS (max cutM cutD)),f1.trans (le_max_left ..),?_⟩
  intro φ hφ V₀ n amps M h0 high recv j t base width hw times near l a₁ a₂ u ν tr la ab bu geom r hr K r₀ r₁ C w p dp z jet χ cχ compact edge bg column Y U wt b a F m Pure V R Ref S low A σ Δ geo feet' Θ e mat full adj fit weak inner raw support deep G₀ rem
  have mv:= (le_max_left ..).trans high
  have M1:=f1.trans mv
  have vp:=zero_lt_one.trans_le M1
  have K1 : 1≤K:=Real.one_le_rpow M1 (sub_nonneg.mpr c1)
  have kp:=zero_lt_one.trans_le K1
  have inc : base∈Icc base (base+width):=⟨le_rfl,by linarith only [hw]⟩
  have amp (i : Fin (n+1)) : 1≤amps i.val:=Real.one_le_rpow h0 (pow_nonneg (by linarith only [hk1]) _)
  have age (i : Fin (n+1)) : 1≤(j i).age:=by rw [(recv i).age];exact Real.one_le_rpow (amp i) (zero_le_one.trans D1)
  have point (i : Fin (n+1)) (x : ℝ) (hx : x∈Icc base (base+width)):=finite_HL_receiver_point_data (recv i) (amp i) (times i) (near i x hx)
  let last:=Fin.last n
  have lastP (x : ℝ) (hx : x∈Icc base (base+width)) : ProtectedActualFootPast φ hφ (j last).speed t x M:=(point last x hx).2.2.1
  have tp : 0<t:=(lastP base inc).2.1.trans_le (sub_le_self _ (by positivity))
  have r1 : r≤1:=Real.rpow_le_one_of_one_le_of_nonpos M1 (by linarith only [d1])
  obtain ⟨center,left,right,jets⟩:=cover (recv last) M1 (zero_le_one.trans D1) (times _) (near last base inc) hr r1 geom
  have high' := (le_max_right ..).trans high
  have high'' := (le_max_right ..).trans high'
  have decayM:=readyD M ((le_max_right ..).trans high'')
  let k₀:=K^(1/3:ℝ)
  have kpos : 0<k₀:=Real.rpow_pos_of_pos kp _
  have cube : k₀^3=K:=by dsimp only [k₀];rw [←Real.rpow_natCast (K^(1/3:ℝ)) 3,←Real.rpow_mul kp.le];norm_num
  have ratio:=reverse_joint_matched_scale M1 hc dd.le kpos cube.ge
  have st : M^(4*c/3-d)<1/J:=by simpa only [neg_sub] using decayM
  have fine:=(mul_le_mul_of_nonneg_left (ratio.1.trans st.le) (zero_le_one.trans jp)).trans_eq (by field_simp : J*(1/J)=1)
  have wt' (i : Fin (n+1)) : (j i).θ=(amps i.val)^(-(2/3+α)):=by rw [(recv i).weight];congr 1;ring
  have buf (i : Fin (n+1)) (x : ℝ) (hx : x∈Icc base (base+width)) :
      x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)):=by
    obtain ⟨lo,hi⟩:=(point i x hx).2.1
    have pos:=mul_nonneg (zero_le_one.trans (age i)) (j i).L.coe_nonneg
    simp only [zero_mul,add_zero];constructor <;> linarith only [lo,hi,pos]
  have jac (x : ℝ) (hx : x∈Ioo base (base+width)) : |deriv U (x+0*(t-0))|≤Cb*M^(4/3:ℝ):=by
    have localJ:=cover (recv last) M1 (zero_le_one.trans D1) (times _) (near last x (mem_Icc_of_Ioo hx)) hr r1
      (l:=x) (u:=x) (by intro y hy;rw [le_antisymm hy.2 hy.1,sub_self,abs_zero];exact mul_nonneg (Real.rpow_nonneg vp.le _) vp.le)
    have h:=localJ.2.2.2 x ⟨le_rfl,le_rfl⟩ 1 (by decide) (by decide)
    change |deriv (physicalKSHeightSlope φ hφ t) (x+0*(t-0))|≤Cb*(amps last.val)^(4/3:ℝ)
    simpa only [zero_mul,add_zero,iteratedDeriv_one,Nat.cast_one,show (1+1/3:ℝ)=4/3 by norm_num] using h
  have cap (x : ℝ) (xx : x∈Icc l u) (xb : x∈Ioo base (base+width)) : (a x)^2≤Cg*M^(2/3:ℝ):=by
    apply readyS M ((le_max_left ..).trans high') (recv last) (zero_le_one.trans D1) (times _) (near last x (mem_Icc_of_Ioo xb)) hr
    by_cases inC : x∈Icc a₁ a₂
    · exact Or.inr (fit x inC xb)
    · apply Or.inl
      have outside : x∈Icc l a₁ ∨ x∈Icc a₂ u:=by
        rcases lt_or_ge x a₁ with hl|hr
        · exact Or.inl ⟨xx.1,hl.le⟩
        · exact Or.inr ⟨le_of_not_ge (fun hu=>inC ⟨hr,hu⟩),xx.2⟩
      exact readyM M ((le_max_left ..).trans high'') (recv last) (zero_le_one.trans D1) (times _) (near last x (mem_Icc_of_Ioo xb)) (weak x outside)
  have foot (x : ℝ) (xx : x∈Ioo base (base+width)) (i : Fin (n+1)):=feet (recv i) (amp i) t (times i) x (near i x (mem_Icc_of_Ioo xx))
  apply core φ hφ M M1 mv tp l a₁ a₂ u (j last).speed ν tr la ab bu K1 fine center left right
    (fun x xx i h1 h4=>(jets x xx i h1 h4).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg vp.le _)))
    V₀ n j hw h0 rfl wt' (fun i=>(recv i).amplitude.le) (fun i=>(point i base inc).1) age jac buf jet χ cχ compact edge cap
    (fun x hx i h1 h4=>(weak x hx i h1 h4).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg kp.le _)))
    inner support (fun x hx=>⟨_,lastP x (mem_Icc_of_Ioo hx)⟩) _ (recv last).amplitude deep
  intro x xx i off
  exact ⟨foot x xx i _ (Set.mem_insert _ _),foot x xx i _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩

end KS.Stability
