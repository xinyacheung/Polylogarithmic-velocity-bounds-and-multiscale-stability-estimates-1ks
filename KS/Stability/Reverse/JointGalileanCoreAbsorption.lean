import KS.Stability.Reverse.JointActualStrippedCoreGap
import KS.Stability.Reverse.JointCenteredCoreSampleJets
import KS.Stability.Reverse.JointActualStrongCorePrice
import KS.Stability.Reverse.JointTrueCoreShape
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- The actual IMS column on a fitted core pays its three positive squares
against the free-ended spectral margin of the positive-diffusion wave after charging its bare gradient. -/
theorem reverse_joint_galilean_core_absorption {κ C B₀ r₀ r₁ : ℝ} (hk : 0<κ) (cp : 0≤C)
    (bp : 1≤B₀) (h₀ : 0≤r₀) (h₁ : r₀<r₁) (hPos : 0<1-3*r₁^4/20) :
    ∃ B : ℝ,∃ L : NNReal,∃ M J₀ : ℝ,0≤B ∧ 0≤M ∧ 1≤J₀ ∧ ∀ (Φ : ℝ → ℝ) (ε₀ ν H : ℝ),ContDiff ℝ 4 Φ →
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
    (ξ k δ η mₛ V₀ speed γ : ℝ),0<k → 0≤δ → 0≤η → η≤1/2 → δ≤1 → K≤V₀ → 0≤γ →
    let ζ := J₀*(V₀/K*r⁻¹/k)
    ζ≤1 → H^4*(δ+ζ)^2≤1 →

    let l := ξ-H/k
    let u := ξ+H/k
    let y := fun x => k*(x-ξ)
    let w := physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
    let b := fun x => -(Real.log (w x))/2
    let a := deriv b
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
    let _raw := fun x => (![ (U₀ x-mₛ)/k^3,deriv U₀ x/(k^3*k),iteratedDeriv 2 U₀ x/(k^3*k^2),
      iteratedDeriv 3 U₀ x/(k^3*k^3),iteratedDeriv 4 U₀ x/(k^3*k^4)] : Fin 5 → ℝ)
    let _ref := fun z => (![Φ z,deriv Φ z,iteratedDeriv 2 Φ z,iteratedDeriv 3 Φ z,iteratedDeriv 4 Φ z] : Fin 5 → ℝ)
    let d := 2*(δ+(B₀+1)*η)+|k⁻¹^2-ε₀|
    let J := fun x i => iteratedDeriv i U₀ x
    let T := fun x i => iteratedDeriv i Φ (y x)
    (∀ x∈Icc l u,|(U₀ x-mₛ)/k^3-Φ (y x)|≤δ) →
    (∀ x∈Icc l u,|Φ (y x)|≤B₀) →
    (∀ x∈Icc l u,∀ (i : ℕ), 1 ≤ i → i ≤ 4 → |J x i/(k^3*k^i)-T x i|≤δ) →
    (∀ x∈Icc l u,∀ (i : ℕ), 1 ≤ i → i ≤ 4 → |T x i|≤B₀) →
    (∀ x∈Icc l u,∀ (i : ℕ), 1 ≤ i → i ≤ 2 → |T x i|≤B₀*Real.exp (-(κ*|y x|))) →
    (∀ x∈Icc l u,|(m x-mₛ)/k^3|≤η) → (∀ x∈Icc l u,|a₀ x/k^3-1|≤η) → d≤1 →
    (∀ x∈Icc l u,∀ y,r⁻¹*(x-y)∈Icc (1:ℝ) 2 → |U₀ y-speed|≤V₀) →
    (∀ x∈Icc l u,∀ y,(-r)⁻¹*(x-y)∈Icc (1:ℝ) 2 → |U₀ y-speed|≤V₀) →
    let R := fun x => 2*C₀.spatialError x*(deriv F x)^2-C₀.pressureError x*(F x)^2/2
    let Ref := fun x => -w x*(deriv (deriv F) x)^2+(w x+2*iteratedDeriv 2 w x)*(deriv F x)^2-V x*(F x)^2/2-R x
    let E := ∫ x in l..u,(deriv (deriv F) x)^2
    let S := fun x => (deriv (deriv Y) x+(a x)^2*Y x)^2+(2*a x*deriv Y x+deriv a x*Y x)^2+(deriv (deriv Y) x)^2
    (∫ x in l..u,Ref x)+γ*(∫ x in l..u,S x)≤
      -(ν-B*Real.exp (-(κ/2)*H)-17*H^4*((L:ℝ)*d+|ε₀|)-γ*M)*(k^3*(F ξ)^2+k*(deriv F ξ)^2+E) := by
  obtain ⟨B,L,hB,G⟩ := reverse_joint_actual_stripped_core_gap hk cp bp h₀ h₁ hPos
  obtain ⟨M,hM,W⟩ := reverse_joint_actual_strong_core_price h₀ h₁ hPos hk (show 1≤2*(B₀+1) by linarith)
  obtain ⟨J₀,j₁,producer⟩ := reverse_joint_centered_core_sample_jets
  refine ⟨B,L,M,J₀,hB,hM,j₁,?_⟩
  intro Φ ε₀ ν H cΦ hH eb ode f ws bs vs tend gap n φ hφ j r hr K hK t base width ht hw htI buf p dp z jet χ cχ compact ξ k δ η ms V₀ speed γ kp d₀ e₀ e₁ dSmall hv γp ζ z₁ small
    l u y w b a bg column Y F U₀ wt C₀ V D P m a₀ raw ref d J T val valb jets refb dcy center amp d₁ left right R Ref E S
  let e := V₀/K*r⁻¹/k
  have vp := hK.trans_le hv
  have ep : 0≤e := by dsimp only [e]; positivity
  have zp : 0≤ζ := mul_nonneg (zero_le_one.trans j₁) ep
  have ecap : e≤1 := (show e≤ζ from (one_mul e).symm.trans_le (mul_le_mul_of_nonneg_right j₁ ep)).trans z₁
  have par x (hx : x∈Icc l u) := producer φ hφ r K V₀ k speed hr hK hv kp ht x (left x hx) (right x hx) ecap
  have mulr : ζ≤(2*(B₀+1))*ζ := (one_mul ζ).symm.trans_le (mul_le_mul_of_nonneg_right (by linarith : 1≤2*(B₀+1)) zp)
  have bounds x (hx : x∈Icc l u) := reverse_joint_true_core_shape kp d₀ dSmall e₁ bp (Real.exp_pos (-(κ*|y x|))).le
    (amp x hx) (center x hx) (J x) (T x) (Φ (y x)) (val x hx) (valb x hx) (jets x hx) (refb x hx) (dcy x hx)
  have gen := W j r hr hK ht hw htI buf jet χ cχ compact ξ k H δ ζ kp hH d₀ dSmall zp z₁ small
    (fun x hx => (bounds x hx).1) (fun x hx => (bounds x hx).2.1) (fun x hx i hi h4 => ((par x hx i hi h4).1).trans (mul_le_mul_of_nonneg_right mulr (pow_nonneg kp.le _)))
    (fun x hx i hi h4 => (par x hx i hi h4).2) (fun x hx => (bounds x hx).2.2)
  have hj x (hx : x∈Icc l u) (i : Fin 5) : |raw x i-ref (y x) i|≤δ := by
    have j1 := jets x hx 1 (by decide) (by decide)
    simp only [J,T,iteratedDeriv_one,pow_one] at j1
    fin_cases i <;> first | exact val x hx | exact j1 | exact jets x hx 2 (by decide) (by decide) | exact jets x hx 3 (by decide) (by decide) | exact jets x hx 4 (by decide) (by decide)
  have hf x (hx : x∈Icc l u) (i : Fin 5) : |ref (y x) i|≤B₀ := by
    have j1 := refb x hx 1 (by decide) (by decide)
    simp only [T,iteratedDeriv_one] at j1
    fin_cases i <;> first | exact valb x hx | exact j1 | exact refb x hx 2 (by decide) (by decide) | exact refb x hx 3 (by decide) (by decide) | exact refb x hx 4 (by decide) (by decide)
  have neg := G Φ ε₀ ν H cΦ hH eb ode tend gap
    j r hr hK ht hw htI buf jet χ cχ compact ξ k δ η ms kp d₀ e₀ e₁ hj hf center amp d₁
  let N := k^3*(F ξ)^2+k*(deriv F ξ)^2+E
  change (∫ x in l..u,S x)≤M*N at gen
  change (∫ x in l..u,Ref x)≤ -(ν-B*Real.exp (-(κ/2)*H)-17*H^4*((L:ℝ)*d+|ε₀|))*N at neg
  change _ ≤ -(ν-B*Real.exp (-(κ/2)*H)-17*H^4*((L:ℝ)*d+|ε₀|)-γ*M)*N
  linarith only [neg,mul_le_mul_of_nonneg_left gen γp]
end KS.Stability





