import KS.Stability.Reverse.JointActualJetMatchedSlots
import KS.Stability.Reverse.JointActualFrozenCoreGap
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- A nonzero-diffusion matched template uses a decaying static gradient
coefficient. The removed constant-tail term is charged on the finite core. -/
theorem reverse_joint_actual_stripped_core_gap {κ C B₀ r₀ r₁ : ℝ} (hk : 0<κ) (cp : 0≤C)
    (bp : 1≤B₀) (h₀ : 0≤r₀) (h₁ : r₀<r₁) (hPos : 0<1-3*r₁^4/20) :
    ∃ B : ℝ,∃ L : NNReal,0≤B ∧ ∀ (Φ : ℝ → ℝ) (ε₀ ν H : ℝ),ContDiff ℝ 4 Φ →
    1≤H → |ε₀|≤B₀ →
    (∀ s,iteratedDeriv 4 Φ s+ε₀*iteratedDeriv 2 Φ s+Φ s*deriv Φ s=0) →
    let f := flankReferenceProfile r₀ r₁
    let wₛ := fun s => f (Φ s)
    let bₛ := fun s => -(2*iteratedDeriv 2 wₛ s)
    let vₛ := fun s => (iteratedDeriv 4 wₛ s+ε₀*iteratedDeriv 2 wₛ s-deriv (wₛ*Φ) s)/2
    (∀ s,H≤|s| → |bₛ s|≤C*Real.exp (-κ*|s|) ∧ |vₛ s|≤C*Real.exp (-κ*|s|)) →
    (∀ (G : ℝ → ℝ),ContDiff ℝ 1 G → (∀ l u,AbsolutelyContinuousOnInterval (deriv G) l u) →
      Integrable (fun x => (deriv (deriv G) x)^2) →
      ν*((G 0)^2+(deriv G 0)^2+(∫ x,(deriv (deriv G) x)^2))≤
        ∫ x,wₛ x*(deriv (deriv G) x)^2+bₛ x*(deriv G x)^2+vₛ x*(G x)^2) →
    ∀ {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (r : ℝ) (hr : 0<r) {K : ℝ} (hK : 0<K)
    {t base width : ℝ} (ht : 0<t) (hw : 0<width)
    (htI : ∀ i,t∈Icc (j i).a (j i).b)
    (buf : ∀ i x,x∈Icc base (base+width) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)))
    {p dp z : CellL2} (jet : CellZeroTraceJet p dp z)
    (χ : ℝ → ℝ) (cχ : ContDiff ℝ 2 χ) (compact : HasCompactSupport χ)
    (ξ k δ η mₛ : ℝ),0<k → 0≤δ → 0≤η → η≤1/2 →

    let l := ξ-H/k
    let u := ξ+H/k
    let y := fun x => k*(x-ξ)
    let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
    let b := fun x => -(Real.log (w x))/2
    let _a := deriv b
    let bg := fun x => (∑ i,(j i).observe 0 0 x t) + b x
    let column := fun x => Real.exp (bg x)*((Real.sqrt width)⁻¹*jetRep z ((x-base)/width))
    let Y := fun x => χ x*column x
    let F := fun x => Real.exp (b x)*Y x
    let U₀ := physicalKSHeightSlope φ hφ t
    let wt := fun x => deriv (fun s => physicalTwoFlankWeight φ hφ r hr K r₀ r₁ s x) t
    let C₀ := physicalFlankReferenceCoefficients φ hφ r hr K r₀ r₁ t
    let V := fun x => iteratedDeriv 4 w x+iteratedDeriv 2 w x-deriv (w*U₀) x-wt x
    let _D := fun x => -(w x+2*(iteratedDeriv 2 w x-C₀.spatialError x))
    let _P := fun x => (V x-C₀.pressureError x)/2
    let m := physicalTwoFlankCenter φ hφ r hr t
    let a₀ := physicalTwoFlankAmplitude φ hφ r hr K t
    let raw := fun x => (![ (U₀ x-mₛ)/k^3,deriv U₀ x/(k^3*k),iteratedDeriv 2 U₀ x/(k^3*k^2),
      iteratedDeriv 3 U₀ x/(k^3*k^3),iteratedDeriv 4 U₀ x/(k^3*k^4)] : Fin 5 → ℝ)
    let ref := fun z => (![Φ z,deriv Φ z,iteratedDeriv 2 Φ z,iteratedDeriv 3 Φ z,iteratedDeriv 4 Φ z] : Fin 5 → ℝ)
    let d := 2*(δ+(B₀+1)*η)+|k⁻¹^2-ε₀|
    (∀ x∈Icc l u,∀ i,|raw x i-ref (y x) i|≤δ) →
    (∀ x∈Icc l u,∀ i,|ref (y x) i|≤B₀) →
    (∀ x∈Icc l u,|(m x-mₛ)/k^3|≤η) → (∀ x∈Icc l u,|a₀ x/k^3-1|≤η) → d≤1 →
    let R := fun x => 2*C₀.spatialError x*(deriv F x)^2-C₀.pressureError x*(F x)^2/2
    let Ref := fun x => -w x*(deriv (deriv F) x)^2+(w x+2*iteratedDeriv 2 w x)*(deriv F x)^2-V x*(F x)^2/2-R x
    let E := ∫ x in l..u,(deriv (deriv F) x)^2
    (∫ x in l..u,Ref x)≤ -(ν-B*Real.exp (-(κ/2)*H)-17*H^4*((L:ℝ)*d+|ε₀|))*(k^3*(F ξ)^2+k*(deriv F ξ)^2+E) := by
  obtain ⟨B,hB,T⟩ := reverse_joint_actual_frozen_core_gap hk cp
  obtain ⟨L,matchJ⟩ := reverse_joint_actual_jet_matched_slots r₀ r₁ B₀ bp
  refine ⟨B,L,hB,?_⟩
  intro Φ ε₀ ν H cΦ hH eb ode f ws bs vs tail gap n φ hφ j r hr K hK t base width ht hw htI buf p dp z jet χ cχ compact ξ k δ η ms kp de ep e₁ l u y w b a bg column Y F U₀ wt C₀ V D P m a₀ raw ref d jets refb center amp d₁ R Ref E
  have cw : ContDiff ℝ 4 ws := ((flankReferenceProfile_contDiff r₀ r₁).of_le (by simp)).comp cΦ
  have wb := cw.continuous_iteratedDeriv 2 (by decide)
  have wv := cw.continuous_iteratedDeriv 4 (by decide)
  have cb : Continuous bs := (continuous_const.mul wb).neg
  have cv : Continuous vs := ((wv.add (continuous_const.mul wb)).sub ((cw.mul cΦ).continuous_deriv (by decide))).div_const 2
  have ds : 0≤d := by dsimp only [d]; positivity
  apply T ws bs vs ν H hH cw.continuous cb cv tail gap j r hr hK h₀ h₁ hPos ht hw htI buf jet χ cχ compact ξ k ((L:ℝ)*d+|ε₀|) kp (add_nonneg (mul_nonneg L.property ds) (abs_nonneg _))
  intro x hx
  have baseJ := matchJ Φ cΦ φ hφ r hr hK t x k (y x) ε₀ δ η ms kp de ep e₁ eb (ode _) (jets x hx) (refb x hx) (center x hx) (amp x hx) d₁
  let y₀ := y x
  have wB := flankReferenceProfile_bounds h₀ h₁ hPos (Φ y₀)
  have sw : |ws y₀|≤1 := (abs_of_pos (wB.1.trans_le wB.2.1)).le.trans wB.2.2
  let G := -(ε₀*ws y₀+2*iteratedDeriv 2 ws y₀)
  have back : |D x-k^2*G|≤((L:ℝ)*d)*k^2 := baseJ.2.1
  have sp : 0≤k^2 := sq_nonneg k
  have e : |k^2*(ε₀*ws y₀)|≤|ε₀| *k^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg sp,mul_comm (|ε₀|) (k^2)]
    apply mul_le_mul_of_nonneg_left _ sp
    simpa only [mul_one] using mul_le_mul_of_nonneg_left sw (abs_nonneg ε₀)
  have ident : D x-k^2*bs (y x)=(D x-k^2*G)-k^2*(ε₀*ws y₀) := by dsimp only [bs,G,y₀]; ring
  refine ⟨le_trans baseJ.1 (by linarith only [abs_nonneg ε₀]),?_,baseJ.2.2.trans ?_⟩
  · rw [ident]
    linarith only [abs_sub (D x-k^2*G) (k^2*(ε₀*ws y₀)),back,e]
  · gcongr; exact le_add_of_nonneg_right (abs_nonneg _)
end KS.Stability


