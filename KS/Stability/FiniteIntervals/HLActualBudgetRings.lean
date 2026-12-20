import KS.Stability.FiniteIntervals.HLActualNormalizedEntropy
import KS.Stability.FiniteIntervals.HLBothRingFluxes
import KS.Stability.FiniteIntervals.HLProductRingCurrents
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
theorem finite_HL_actual_budget_rings (R₀ eps c : ℝ) (hR : 2≤R₀) (hc : 0<c) :
    ∃ H : ℝ, 0≤H ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p epoch x₀ r L temp t y q m₀ m ρ w E V D drop : ℝ}, 1≤L → r^2≤1 → 0<temp → 1/L≤temp → temp≤1 →
    0<w → w≤1 → 0≤E → |m|≤R₀ → |V|≤R₀ → |D|≤R₀ →
    (∀ s∈Icc (t-3*w) (t+3*w),0<epoch+r^4*(L*s)) →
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
    let f := fun s z => temp*((v s z)^2-V)/2
    let g := fun s z => temp*(finiteProtectedHLEntropyFlux (U s z) m-finiteProtectedHLEntropyStress (U s) ν η m z-m*V/2)-
      hLPressureFlux (U s) (psix s) z m V D ν η eps temp
    let R := fun s z => Real.exp ((ψ s z-F s z)/temp)*(deriv (fun j => χ j z) s*f s z+deriv (χ s) z*g s z)
    let A := ∫ z,W z.1 z.2 ∂μ
    let edge := fun s z => Real.exp ((ψ s z-F s z)/temp)*deriv (χ s) z
    let P := fun σ s z => edge s z*(ν*σ*D*iteratedDeriv 2 (U s) z+η*σ*D*v s z)
    (∀ s∈Icc (t-3*w) (t+3*w),∀ z∈Icc (y-3*w) (y+3*w), |U s z|≤1 ∧ |e s z|≤E) →
    c*temp^2≤A → 4*temp*Real.log (1/temp)≤drop →
    (∀ s∈Icc (t-3*w) (t+3*w),∀ z∈Icc (y-3*w) (y+3*w),
        deriv (fun v => χ v z) s≠0 ∨ deriv (χ s) z≠0 → ψ s z-F s z≤ -drop) →
    (∀ z∈S,|psix z.1 z.2-m|≤R₀ ∧ |v z.1 z.2|≤R₀ ∧ |deriv (U z.1) z.2/L|≤R₀ ∧
        |iteratedDeriv 2 (U z.1) z.2/L^2|≤R₀ ∧ |iteratedDeriv 3 (U z.1) z.2/L^3|≤R₀) →
    |∫ z,R z.1 z.2 ∂μ|/A≤H*temp^2 ∧ ∀ σ, |σ|≤1 → |∫ z,P σ z.1 z.2 ∂μ|/A≤H*temp^2 := by
  obtain ⟨K,hK,price⟩ := finite_HL_product_ring_currents
  obtain ⟨B,hB,flux⟩ := finite_HL_both_ring_fluxes R₀ eps hR
  refine ⟨36*(K*B)/c,by positivity,?_⟩
  intro φ hφ p epoch x₀ r L temp t y q m₀ m ρ w E V D drop hL hr hp lo hi hw w₁ hE hm hV hD htime
    F U ψ χ W S μ ν η e psix v f g R A edge P cap mass floor dropRing jets
  have Bpos : 0≤B := zero_le_one.trans hB
  have lpos : 0<L := lt_of_lt_of_le zero_lt_one hL
  obtain ⟨cw,_,_,_,_,_,_⟩ := finite_HL_cap_weight_regularity (q:=q) (m:=m₀) (ρ:=ρ) (temp:=temp)
    φ hφ lpos zero_le_one hE hw htime cap
  obtain ⟨cψ,_,cψt,cψx,cχt,cχx⟩ := finite_HL_cap_test_continuous (F t y) t y q m₀ ρ w hw
  have cF := finite_HL_joint_height φ hφ lpos zero_le_one hE htime cap
  let ζ := fun s z => Real.exp ((ψ s z-F s z)/temp)
  let edge' := fun s z => ζ s z*deriv (χ s) z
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
  have cR : ContinuousOn (fun z : ℝ × ℝ => R z.1 z.2) S :=
    cζ.mul ((cχt.continuousOn.mul ((continuousOn_const.mul ((cv.pow 2).sub continuousOn_const)).div_const 2)).add
      (cχx.continuousOn.mul ((continuousOn_const.mul cQ).sub cJ)))
  have bound (s z : ℝ) (hs : s∈Icc (t-3*w) (t+3*w)) (hz : z∈Icc (y-3*w) (y+3*w)) (σ : ℝ) (hb : |σ|≤1) : |f s z|+|g s z|≤B ∧ |ν*σ*D*iteratedDeriv 2 (U s) z+η*σ*D*v s z|≤B := by
    obtain ⟨ps,vs,b₁,b₂,b₃⟩ := jets (s,z) ⟨hs,hz⟩
    exact flux (U s) (psix s) z m V D r L temp σ hL hp lo hi hr hb hm vs ps hV hD b₁ b₂ b₃
  constructor
  · exact price hw w₁ hp hc Bpos F ψ f g cWt cR mass floor (fun s hs z hz nz =>
      ⟨dropRing s hs z hz nz,(bound s z hs hz 0 (by norm_num)).1⟩)
  · intro σ hσ
    let Q := fun s z => ν*σ*D*iteratedDeriv 2 (U s) z+η*σ*D*v s z
    have cq : ContinuousOn (Function.uncurry Q) S := (continuousOn_const.mul c₂).add (continuousOn_const.mul cv)
    have J := price hw w₁ hp hc Bpos F ψ (fun _ _ => 0) Q cWt
      (cζ.mul ((cχt.continuousOn.mul continuousOn_const).add (cχx.continuousOn.mul cq))) mass floor
      (fun s hs z hz nz => ⟨dropRing s hs z hz nz,by simpa only [abs_zero,zero_add] using (bound s z hs hz σ hσ).2⟩)
    simpa only [P,edge,Q,mul_zero,zero_add,mul_assoc] using J

end KS.Stability
