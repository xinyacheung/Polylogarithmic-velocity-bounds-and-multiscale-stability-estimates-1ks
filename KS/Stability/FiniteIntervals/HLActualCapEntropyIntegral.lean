import KS.Stability.FiniteIntervals.HLWeightedDivergenceRep
import KS.Stability.FiniteIntervals.HLIntegratePressurePayment
import KS.Stability.FiniteIntervals.HLPressureFluxJoint
import KS.Stability.FiniteIntervals.ProtectedHLActualEntropyConsumer
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Integrated relative entropy on one true compact cap. The only boundary
term left contains the derivatives of the cutoff and undifferentiated
physical currents. The negative graph is spent only once. -/
theorem finite_HL_actual_cap_entropy_integral (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p epoch x₀ r L temp t y q m₀ m ρ w M E eps V D B C : ℝ} (hL : 0<L) (hM : 0≤M)
    (hE : 0≤E) (hw : 0<w) (hρ : 0<ρ) (hp : 0<temp) (heps : 0<eps) (hV : 0≤V) (hDB : D≤B) (hB : 1≤B)
    (curv : |temp*(-2/ρ)|≤C*D^2) (htime : ∀ s∈Icc (t-3*w) (t+3*w),0<epoch+r^4*(L*s)) :
    let F := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let ψ := hLCapTest (F t y) t y q m₀ ρ
    let χ := hLCut t y w
    let W := finiteProtectedHLGibbsWeight ψ F χ temp
    let S := Icc (t-3*w) (t+3*w) ×ˢ Icc (y-3*w) (y+3*w)
    let μ := (volume.restrict (Ioc (t-3*w) (t+3*w))).prod (volume.restrict (Ioc (y-3*w) (y+3*w)))
    let ν := (L^3)⁻¹
    let η := r^2/L
    let e := fun s z => -ν*iteratedDeriv 3 (U s) z-η*deriv (U s) z
    let psix := fun (_s z : ℝ) => m₀-2*(z-y)/ρ
    let v := fun s z => U s z-m
    let cost := (ν/temp^3)*finiteProtectedHLFourthCostCoefficient B C eps+4*η/temp
    let Lhs := fun s z => W s z*((v s z)^4/12+V*(v s z)^2/4+(1-5*eps)*temp*ν*(iteratedDeriv 2 (U s) z)^2)
    let Core := fun s z => W s z*((q-2*(s-t)/ρ+m*psix s z-m^2/2)*((v s z)^2-V)/2+(psix s z-m)*(v s z)^3/3)+
      cost*W s z*(D^2+(v s z)^4+V^2)+(temp*η^2/(4*eps*ν))*W s z*(v s z)^2
    let f := fun s z => temp*((v s z)^2-V)/2
    let g := fun s z => temp*(finiteProtectedHLEntropyFlux (U s z) m-finiteProtectedHLEntropyStress (U s) ν η m z-m*V/2)-
      hLPressureFlux (U s) (psix s) z m V D ν η eps temp
    let R := fun s z => Real.exp ((ψ s z-F s z)/temp)*(deriv (fun j => χ j z) s*f s z+deriv (χ s) z*g s z)
    (∀ s∈Icc (t-3*w) (t+3*w),∀ z∈Icc (y-3*w) (y+3*w), |U s z|≤M ∧ |e s z|≤E) →
    (∀ z∈S,|psix z.1 z.2-m|≤D ∧ |v z.1 z.2|≤2) →
    (∫ z,Lhs z.1 z.2 ∂μ)≤(∫ z,Core z.1 z.2 ∂μ)+(∫ z,R z.1 z.2 ∂μ) := by
  intro F U ψ χ W S μ ν η e psix v cost Lhs Core f g R cap price
  have ab : t-3*w≤t+3*w := by linarith
  have lh : y-3*w≤y+3*w := by linarith
  obtain ⟨cw,wt,wx,wC,wT,bt,bx⟩ := finite_HL_cap_weight_regularity (q:=q) (m:=m₀) (ρ:=ρ) (temp:=temp)
    φ hφ hL hM hE hw htime cap
  have div := finite_HL_weighted_divergence_representative φ hφ (p:=p) (x₀:=x₀) (m:=m) (V:=V) (temp:=temp)
    hL ab lh htime W cw (by exact wt) (by exact wx)
    (fun z hz => ⟨wT z hz,(wC z.1 hz.1).differentiable (by norm_num) z.2⟩)
    (fun z _ => bt z) (fun s _ => bx s)
  let Div := fun s z => temp*(deriv (fun j => W j z*((U j z-m)^2/2)) s+
      deriv (fun x => W s x*(finiteProtectedHLEntropyFlux (U s x) m-finiteProtectedHLEntropyStress (U s) ν η m x)) z)-
      (temp*V/2)*(deriv (fun j => W j z) s+m*deriv (W s) z)
  have cDiv : ContinuousOn (fun z : ℝ × ℝ => Div z.1 z.2) S := div.1
  have zDiv : (∫ z,Div z.1 z.2 ∂μ)=0 := div.2
  obtain ⟨cψ,_,cψt,cψx,cχt,cχx⟩ := finite_HL_cap_test_continuous (F t y) t y q m₀ ρ w hw
  have cF := finite_HL_joint_height φ hφ hL hM hE htime cap
  let ζ := fun s z => Real.exp ((ψ s z-F s z)/temp)
  let edge := fun s z => ζ s z*deriv (χ s) z
  have cζ : ContinuousOn (Function.uncurry ζ) S := Real.continuous_exp.comp_continuousOn ((cψ.continuousOn.sub cF).div_const temp)
  have ce : ContinuousOn (Function.uncurry edge) S := cζ.mul cχx.continuousOn
  have H (k) (hk : k≤4) := finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀) (l:=y-3*w) (h:=y+3*w) htime k hk
  have cU := H 0 (by decide)
  have c₁ := H 1 (by decide)
  simp only [iteratedDeriv_zero] at cU
  simp only [iteratedDeriv_one] at c₁
  have c₂ := H 2 (by decide)
  have cv : ContinuousOn (fun z : ℝ × ℝ => v z.1 z.2) S := cU.sub continuousOn_const
  have cps : ContinuousOn (fun z : ℝ × ℝ => psix z.1 z.2) S := cψx.continuousOn
  have cpt : ContinuousOn (fun z : ℝ × ℝ => q-2*(z.1-t)/ρ) S := cψt.continuousOn
  have cWt : ContinuousOn (fun z : ℝ × ℝ => W z.1 z.2) S := cw
  obtain ⟨cJ,cQ⟩ := finite_HL_pressure_flux_joint (u:=U) (psix:=psix) m V D ν η eps temp cU c₁ c₂ (H 3 (by decide)) cps
  let edge₀ := fun s z => temp*ζ s z*(deriv (fun j => χ j z) s*((v s z)^2-V)/2+
    deriv (χ s) z*(finiteProtectedHLEntropyFlux (U s z) m-finiteProtectedHLEntropyStress (U s) ν η m z-m*V/2))
  have c₀ : ContinuousOn (fun z : ℝ × ℝ => edge₀ z.1 z.2) S :=
    (continuousOn_const.mul cζ).mul (((cχt.continuousOn.mul ((cv.pow 2).sub continuousOn_const)).div_const 2).add (cχx.continuousOn.mul cQ))
  have cLhs : ContinuousOn (fun z : ℝ × ℝ => Lhs z.1 z.2) S :=
    cWt.mul ((((cv.pow 4).div_const 12).add ((continuousOn_const.mul (cv.pow 2)).div_const 4)).add (continuousOn_const.mul (c₂.pow 2)))
  have cCore : ContinuousOn (fun z : ℝ × ℝ => Core z.1 z.2) S := by
    dsimp only [Core]
    fun_prop (disch := assumption)
  let RHS := fun s z => -Div s z+Core s z+edge₀ s z
  have cRhs : ContinuousOn (Function.uncurry RHS) S := (cDiv.neg.add cCore).add c₀
  have P := finite_HL_integrate_pressure_payment (m:=m) (V:=V) (D:=D) (ν:=ν) (η:=η) (eps:=eps) (temp:=temp)
    ab lh U W psix edge Lhs RHS
    (fun s hs => (finiteProtectedHLSlowVelocity_space_smooth φ hφ (htime s hs)).of_le (by norm_num))
    wC (by intro s _; change ContDiff ℝ 1 (fun z : ℝ => m₀-2*(z-y)/ρ); fun_prop)
    (fun s _ => bx s) cLhs cRhs ce cJ (by
      intro s hs z hz
      obtain ⟨_,_,Ccut⟩ := HL_cut_derivatives
      obtain ⟨hpos,_,tc,xc,_⟩ := Ccut hw t y s z
      obtain ⟨pt,px,pxx⟩ := finite_HL_cap_test_jets (F t y) t y q m₀ ρ s z
      obtain ⟨ph,vh⟩ := price (s,z) ⟨hs,hz⟩
      have pay := physicalKS_finiteProtectedHL_actual_entropy_consumer φ hφ (p:=p) (x₀:=x₀) hL (htime s hs) hp heps
        ψ χ (psix s) hpos pt px pxx tc.differentiableAt.hasDerivAt xc.differentiableAt.hasDerivAt
        hV ph (by exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hρ.le) vh hDB hB curv
      dsimp only at pay
      dsimp only [RHS,Lhs,Div,Core,edge₀,edge,ζ,v,cost,ν,η,psix,U,W,ψ,χ,F]
      linarith only [pay])
  have cR : ContinuousOn (fun z : ℝ × ℝ => R z.1 z.2) S :=
    cζ.mul ((cχt.continuousOn.mul ((continuousOn_const.mul ((cv.pow 2).sub continuousOn_const)).div_const 2)).add
      (cχx.continuousOn.mul ((continuousOn_const.mul cQ).sub cJ)))
  have I (f : ℝ × ℝ → ℝ) (cf : ContinuousOn f S) : Integrable f μ :=
    (finite_HL_rectangle_integrals ab lh (Function.curry f) cf).1
  have ID := I _ cDiv
  have IC := I _ cCore
  have IR := I _ cR
  apply P.trans_eq
  calc _ = ∫ z,(-Div z.1 z.2+Core z.1 z.2)+R z.1 z.2 ∂μ := by
         apply integral_congr_ae; apply Eventually.of_forall; intro z
         dsimp only [RHS,edge₀,edge,R,ζ,g,f]; ring
       _ = _ := by
         have A := integral_add (ID.neg.add IC) IR
         have B := integral_add ID.neg IC
         simp only [Pi.add_apply,Pi.neg_apply] at A B
         rw [A,B,integral_neg,zDiv,neg_zero,zero_add]
end KS.Stability
