import KS.Stability.Reverse.JointActualPaidMatchedCell
import KS.Stability.Reverse.JointMatchedCellGeometry
import KS.Stability.Reverse.JointMatchedCellRate
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- True joint strong-cell budget with weak shoulders, actual ancestor feet, and unspent geometric and curvature reserves. -/
theorem reverse_joint_actual_deep_matched_cell {r₀ r₁ C_U α g Q Ccap ε κ c E d : ℝ} (ha : 0<α) (hg : 0<g ∧ g<1)
    (hκ : 2*κ<α) (hEx : 0<4/3-α-2*κ) (wg : α+2*κ<4*c/3) (fg : α+2*κ+4*c<d) (c₀ : 0≤c) (c₁ : c≤1) (ep : 0≤E) (hQ : 0≤Q) (hC : 0≤Ccap) (hε : 0<ε)
    (h₀ : 0≤r₀) (h₁ : r₀<r₁) (hPos : 0<1-3*r₁^4/20) (hU₀ : 0≤C_U)
    (η : ℝ) (hd : 0<d) (hη : 0<η) :
    ∃ m₀ B B₂ B₀ B₄ J₀ : ℝ,1≤m₀ ∧ 0≤B ∧ 0≤B₂ ∧ 0≤B₀ ∧ 0≤B₄ ∧ 1≤J₀ ∧
      ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (M : ℝ) (hM : 1≤M),m₀≤M →
      ∀ {t : ℝ},0<t → ∀ (l a₁ a₂ u speed ν tr : ℝ),l≤a₁ → a₁≤a₂ → a₂≤u →
      let r := M^(-1/3+d)
      let hr := Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) (-1/3+d)
      let K := M^(1-c)
      1≤K → J₀*(M/K*r⁻¹/K^(1/3:ℝ))≤1 →
      let C := physicalFlankReferenceCoefficients φ hφ r hr K r₀ r₁ t
      let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
      (∀ x∈Icc l u,|C.velocity x-speed|≤M) →
      (∀ x∈Icc l u,∀ y,r⁻¹*(x-y)∈Icc (1:ℝ) 2 → |C.velocity y-speed|≤M) →
      (∀ x∈Icc l u,∀ y,(-r)⁻¹*(x-y)∈Icc (1:ℝ) 2 → |C.velocity y-speed|≤M) →
      (∀ x∈Icc l u,∀ n,1≤n → n≤4 → |iteratedDeriv n C.velocity x|≤C_U*M^(1+(n:ℝ)/3)) →
      ∀ (V₀ : ℝ) (n : ℕ) (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) {base width : ℝ} (_hw : 0<width),
    1≤V₀ → M=scaleAmplitude V₀ g n →
    (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+α))) →
    (∀ i,((j i).L:ℝ)≤scaleAmplitude V₀ g i.val) →
    ∀
    (_htI : ∀ i,t∈Icc (j i).a (j i).b)
    (_ages : ∀ i,1≤(j i).age)
    (_jac : ∀ x∈Ioo base (base+width),|deriv (physicalKSHeightSlope φ hφ t) (x+0*(t-0))|≤Q*M^(4/3:ℝ))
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
    let _Pure := fun x => -(deriv (deriv Y) x+(a x)^2*Y x)^2+
      (2*a x*deriv Y x+deriv a x*Y x)^2+(deriv Y x)^2-(a x*Y x)^2+m x*(Y x)^2
    let V := fun x => iteratedDeriv 4 w x+iteratedDeriv 2 w x-deriv (w*U) x-wt x
    let R := fun x => 2*C.spatialError x*(deriv F x)^2-C.pressureError x*(F x)^2/2
    let Ref := fun x => -w x*(deriv (deriv F) x)^2+
      (w x+2*iteratedDeriv 2 w x)*(deriv F x)^2-V x*(F x)^2/2-R x
    let S := fun x => (deriv (deriv Y) x+(a x)^2*Y x)^2+(2*a x*deriv Y x+deriv a x*Y x)^2+(deriv (deriv Y) x)^2
    let m₀' := min (1-3*r₁^4/20) (17/20)
    let _W := 1+2*B₂*K^(2/3:ℝ)
    let _P := B₀*K^(4/3:ℝ)/2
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
    (∀ x∈Icc l u,x∈Ioo base (base+width) → (a x)^2≤Ccap*M^(2/3:ℝ)) →
    (∀ x,x∈Icc l a₁ ∨ x∈Icc a₂ u → ∀ i, 1 ≤ i → i ≤ 4 → |iteratedDeriv i U x|≤C_U*K^(1+(i:ℝ)/3)) →
    (∫ x in a₁..a₂,Ref x)+(2*ε)*(∫ x in a₁..a₂,S x)≤-ν*(tr+(∫ x in a₁..a₂,(deriv (deriv F) x)^2)) →
    let _raw := fun x => full x+(geo x+Δ x/16)*(Y x)^2
    tsupport Y⊆Icc l u →
    (∀ x∈Ioo base (base+width),∃ p,ProtectedActualFootPast φ hφ p t x M) →
    (∀ x∈Ioo base (base+width),∀ i,
      let off := x-(j i).speed*(t-(j i).epoch)
      |e ((j i).finiteLeft t off+(j i).speed*(t-(j i).epoch))|≤E ∧
      |e ((j i).finiteRight t off+(j i).speed*(t-(j i).epoch))|≤E) →
    ((j (Fin.last n)).L:ℝ)=M →
    (∀ x∈Icc l u,Y x≠0 → (j (Fin.last n)).age*M^(2-κ)/2≤(j (Fin.last n)).bareObservation 0 0 t x) →
    let G₀ := fun x => (j (Fin.last n)).θ/2*((j (Fin.last n)).observedGeometry 0 0 t x)
    let rem := fun x => full x+(geo x-G₀ x+Δ x/16)*(Y x)^2
    IntervalIntegrable rem volume l u ∧
    (∫ x in l..u,rem x)+(ε/2)*(∫ x in l..u,S x)+ν*tr+
      (min ν m₀'-2*η-14*ε)*(∫ x in l..u,(deriv (deriv F) x)^2)≤
      -(M^(4/3-α-2*κ)/128)*(∫ x in l..u,(Y x)^2) := by
  obtain ⟨stop,B,B₂,B₀,Bw,J₀,sp,bp,b₂,b₀,bw,jp,P⟩ := reverse_joint_actual_paid_matched_cell ha hg hκ hEx hQ hC hε h₀ h₁ hPos hU₀ d η hd hη
  let low₀ := min (1-3*r₁^4/20) (17/20)
  have lp : 0<low₀ := lt_min hPos (by norm_num)
  obtain ⟨m,_,R₀⟩ := reverse_joint_matched_cell_rate ha.le hEx wg fg hκ c₁ lp hη hε bp b₂ b₀ bw ep (Q:=Q)
  refine ⟨max stop m,B,B₂,B₀,Bw,J₀,sp.trans (le_max_left _ _),bp,b₂,b₀,bw,jp,?_⟩
  intro φ hφ M hM large t ht l a₁ a₂ u speed ν tr la ab bu r hr K K₁ sample cf w center left right jets V₀ n j base width hw vp eqM wt len htI ages jac buf p dp z jet χ cχ compact edge
    bg col Y U time b a F mcoeff Pure V R Ref S low W P₀ A σ Δ geo feet Θ e mat full adj cap weak core raw loc past far last deep G₀ rem
  have H := P φ hφ M c hM ((le_max_left _ _).trans large) c₀ ht l a₁ a₂ u speed ν tr la ab bu K₁ sample center left right jets
    V₀ n j hw vp eqM wt len htI ages jac buf jet χ cχ compact edge cap weak core E ep loc past far
  let mass := ∫ x in l..u,(Y x)^2
  let coeff := (P₀+(W/2)^2/η+(2*ε)*(Bw*K^(4/3:ℝ)+(Bw*K^(2/3:ℝ)/2)^2))/low+B*M^(4/3+4*c-d)+1+
      34*(1+ε⁻¹)*(Q+1)^2*M^(4/3-2*α)+M^(4/3-α-2*κ)/256+E*M^(-2/3-α)
  have rate : coeff≤M^(4/3-α-2*κ)/128 := R₀ M ((le_max_right _ _).trans large)
  have lu := (la.trans ab).trans bu
  have mp := zero_lt_one.trans_le hM
  have lp₀ : (j (Fin.last n)).θ=M^(-2/3-α) := by
    rw [wt,Fin.val_last,←eqM]; congr 1;ring
  obtain ⟨cy,_,_,_,_,_,_⟩ := reverse_joint_flank_canonical_regularity j r hr (zero_lt_one.trans_le K₁) h₀ h₁ hPos jet t base width ht hw htI buf
  have NY : MemLp Y 2 volume := (cχ.continuous.mul cy.continuous).memLp_of_hasCompactSupport compact.mul_right
  have G := reverse_joint_matched_cell_geometry j mp htI lu last lp₀ Y full NY deep H.1
  change IntervalIntegrable rem volume l u ∧ (∫ x in l..u,rem x)+(M^(4/3-α-2*κ)/64)*mass≤∫ x in l..u,raw x at G
  change IntervalIntegrable raw volume l u ∧ (∫ x in l..u,raw x)+(ε/2)*(∫ x in l..u,S x)+ν*tr+
    (min ν low-2*η-14*ε)*(∫ x in l..u,(deriv (deriv F) x)^2)≤coeff*mass at H
  have pos : 0≤mass := intervalIntegral.integral_nonneg lu (fun x _ => sq_nonneg (Y x))
  refine ⟨G.1,?_⟩
  change _ ≤ -(M^(4/3-α-2*κ)/128)*mass
  linarith only [G.2,H.2,mul_le_mul_of_nonneg_right rate pos]
end KS.Stability
