import KS.Stability.JointWalls.ProtectedShellSlice
import KS.Stability.JointWalls.ProtectedMoment
import KS.Stability.JointWalls.ProtectedRate
import KS.Stability.JointWalls.TrueFootCharge
import KS.Stability.JointWalls.PressureSplit
import KS.Stability.JointWalls.TiltedAncestorMaterial
import KS.Stability.JointWalls.ProtectedShellCoefficient
import KS.Stability.Reverse.IntegratedDeepCost
import KS.Stability.Reverse.PhysicalWeightedPair
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Uniform in the spatial region, with no deep-gap condition. The actual
weighted jet keeps curvature and material dissipation simultaneously. -/
theorem joint_wall_protected_signed_shell {a g κ : ℝ} (ha : 0<a)
    (hg : 0<g ∧ g<1) (hκ₀ : 0≤κ) (hκ : 2*κ<a) (hE : 0<4/3-a-2*κ) :
    ∃ C m : ℝ,1≤C ∧ 1<m ∧ ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) {p dp z : CellL2}
      (_H : CellZeroTraceJet p dp z) (t l w o u β E₀ k : ℝ),
      let V := scaleAmplitude V₀ g n
      let q := fun y : ℝ => Real.exp (2*((∑ i,(j i).observe 0 0 (l+w*y) t)+β*(l+w*y-(o+u*t))))
      0<t → 0<w → 1≤V₀ → m≤V → (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+a))) →
      (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) →
      (∀ i,t∈Icc (j i).a (j i).b) →
      (∀ i x,x∈Icc l (l+w) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) →
      (∀ i,1≤(j i).age) → (∀ x∈Ioo l (l+w),∃ p₀,ProtectedActualFootPast φ hφ p₀ t x V) →
      1≤k → k^3=2*V → |β|≤k → 0≤E₀ →
      (∀ x∈Ioo l (l+w),|physicalKSHeightSlope φ hφ t x-u|≤k^3) →
      (∀ x∈Ioo l (l+w),∀ i,
        let z := x-(j i).speed*(t-(j i).epoch)
        |physicalKSHeightLinearTerm φ hφ t ((j i).finiteLeft t z+(j i).speed*(t-(j i).epoch))|≤E₀ ∧
        |physicalKSHeightLinearTerm φ hφ t ((j i).finiteRight t z+(j i).speed*(t-(j i).epoch))|≤E₀) →
      let G := fun x => ∑ i,(j i).θ/2*((j i).observedGeometry 0 0 t x)
      let A := fun x => deriv (fun ξ => ∑ i,(j i).observe 0 0 ξ t) x+β
      let Δ := fun x => ∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
      ∃ (B : C(ℝ,ℝ)) (D Z : CellL2),
        (∀ y∈Icc (0:ℝ) 1,B y=(∑ i,(j i).observe 0 0 (l+w*y) t)+β*(l+w*y-(o+u*t))) ∧
        C1ZeroExtension (ancestorExp B p) D Z ∧
        let Y := fun x : ℝ => (Real.sqrt w)⁻¹*jetRep Z ((x-l)/w)
        let Q := fun x => A x^2*Y x
        let L := fun x => deriv A x*Y x
        (∫ x, -(deriv (deriv Y) x+Q x)^2+(2*(A x*deriv Y x)+L x)^2+(deriv Y x)^2-(A x*Y x)^2)+
          (∫ x,(physicalFiniteSignedWeakPressure j 0 0 (t,x)-β*(physicalKSHeightSlope φ hφ t x-u))*(Y x)^2) ≤
          -(1/4:ℝ)*(w⁻¹^4*‖Z‖^2)-(∫ x,Δ x*(Y x)^2)/8-(∫ x,G x*(Y x)^2)+
          (C+E₀)*k^4*roughCellPair q p p := by
  obtain ⟨C,m,hC,hm,Cut⟩ := joint_wall_protected_shell_slice ha hg hκ hE
  obtain ⟨Q₀,m',hQ,hm',Cap⟩ := joint_wall_protected_shell_coefficient ha hg
  obtain ⟨L,hL,Fee⟩ := joint_wall_true_foot_charge ha hg
  let C₀ := max C Q₀
  let C₁ := 4110+2*C₀
  have hc : 1≤C₀ := hC.trans (le_max_left ..)
  refine ⟨C₁,max (max m m') L,by dsimp only [C₁]; linarith only [hc],hL.trans_le (le_max_right ..),?_⟩
  intro V₀ n φ hφ j p dp z H t l w o u β E₀ k V q ht hw h0 hV wθ cap htI buf ages past hk amp tilt hE₀ speed feet G A Δ
  have hmV : m≤V := (le_max_left m m').trans ((le_max_left ..).trans hV)
  have hqV : m'≤V := (le_max_right m m').trans ((le_max_left ..).trans hV)
  have hfV : L≤V := (le_max_right ..).trans hV
  have v1 := hm.le.trans hmV
  obtain ⟨B,hD,Z,hB,hZ,coer⟩ := Cut V₀ n φ hφ j H t l w o u β ht hw h0 hmV wθ cap htI buf ages past
  have Ucap := (Cap V₀ n φ hφ j t l w β ht hw h0 hqV wθ cap htI buf ages past).1
  refine ⟨B,hD,Z,hB,hZ,?_⟩
  intro Y Q L₀
  have off (x : ℝ) (hx : x∉Ioo l (l+w)) : Y x=0 := by
    have d : (x-l)/w≤0 ∨ 1≤(x-l)/w := by
      by_cases h : x≤l
      · exact Or.inl (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hw.le)
      · apply Or.inr
        apply (le_div_iff₀ hw).mpr
        have := le_of_not_gt (fun h' => hx ⟨lt_of_not_ge h,h'⟩)
        linarith
    dsimp only [Y]
    rw [(hZ.outside _ d).1,mul_zero]

  have NY := (reverse_physical_zero_jet hZ l w hw).2.2.2.2.1
  let foot := fun x => ∑ i,(j i).θ/2*(j i).observedFootError 0 0 (t,x)
  let e := physicalKSHeightLinearTerm φ hφ t
  let S := fun x => physicalFiniteSignedWeakPressure j 0 0 (t,x)*(Y x)^2
  let U := physicalKSHeightSlope φ hφ t
  obtain ⟨If,paid⟩ := Fee V₀ n φ hφ j t l w E₀ Y NY off h0 hfV hE₀ wθ cap feet
  obtain ⟨iS,split⟩ := joint_wall_pressure_split_of_integrable j t l w ht htI Y NY off If
  change (∫ x,S x)=(∫ x,deriv U x*(Y x)^2)/2-((∑ i,(j i).θ)/2)*(∫ x,e x*(Y x)^2)+
    (∫ x,foot x*(Y x)^2)-(∫ x,G x*(Y x)^2)-(∫ x,Δ x*(Y x)^2)/4 at split
  have uc : ContDiff ℝ 1 U := (physicalKSHeightSlope_space_contDiff_four φ hφ ht).of_le (by norm_num)
  have slope := (joint_wall_protected_moment NY (measurable_deriv U) off Ucap).2
  obtain ⟨iDrift,drift⟩ := joint_wall_protected_moment (F:=fun x => -(β*(U x-u))) NY
    (measurable_const.mul (uc.continuous.measurable.sub measurable_const)).neg off (fun x hx => by
      rw [abs_neg]; exact joint_wall_tilt_material_cost (zero_le_one.trans hk) tilt (speed x hx))
  have ms := reverse_physical_weighted_pair B p hD Z hZ l w hw (fun _ => 1)
  simp only [one_mul] at ms
  have mass : (∫ x,(Y x)^2)=roughCellPair q p p := by
    apply ms.trans
    apply integral_congr_ae (μ := cellMeasure)
    filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with x hx
    dsimp only [q]
    rw [hB x (mem_Icc_of_Ioc hx)]
  have nonneg : 0≤roughCellPair q p p := mass ▸ integral_nonneg (fun _ => sq_nonneg _)
  change (∫ x,foot x*(Y x)^2)≤(E₀*V^(-2/3-a))*(∫ x,(Y x)^2) at paid
  rw [mass] at paid slope drift
  let sp := ∫ x, -(deriv (deriv Y) x+Q x)^2+(2*(A x*deriv Y x)+L₀ x)^2+(deriv Y x)^2-(A x*Y x)^2
  change sp-((∑ i,(j i).θ)/2)*(∫ x,e x*(Y x)^2)-(∫ x,Δ x*(Y x)^2)/4≤
    -(1/4:ℝ)*(w⁻¹^4*‖Z‖^2)-(∫ x,Δ x*(Y x)^2)/8+
    (4+V^(4/3-a-2*κ)/256+C*V^(4/3:ℝ)+4104*β^4)*roughCellPair q p p at coer
  have rate := joint_wall_protected_rate (F:=0) (K:=0) v1 hk amp tilt ha.le hκ₀ (zero_le_one.trans hc) le_rfl le_rfl (zero_le_one.trans v1)
  simp only [zero_mul,add_zero] at rate
  have small : V^(-2/3-a)≤k^4 := (Real.rpow_le_one_of_one_le_of_nonpos v1 (by linarith only [ha])).trans (one_le_pow₀ hk)
  have ecost := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left small hE₀) nonneg
  have vp : 0≤V^(4/3:ℝ)*roughCellPair q p p := mul_nonneg (Real.rpow_nonneg (zero_le_one.trans v1) _) nonneg
  have combine : (∫ x,(physicalFiniteSignedWeakPressure j 0 0 (t,x)-β*(U x-u))*(Y x)^2)=
      (∫ x,S x)+(∫ x,-(β*(U x-u))*(Y x)^2) := by
    change Integrable (fun x => -(β*(U x-u))*(Y x)^2) at iDrift
    change Integrable S at iS
    rw [←integral_add iS iDrift]
    apply integral_congr_ae
    exact .of_forall fun x => by dsimp only [S];ring
  change sp+(∫ x,(physicalFiniteSignedWeakPressure j 0 0 (t,x)-β*(U x-u))*(Y x)^2)≤_
  rw [combine]
  dsimp only [C₁]
  nlinarith only [coer,split,paid,slope,drift,ecost,mul_le_mul_of_nonneg_right rate nonneg,
    mul_le_mul_of_nonneg_right (show C≤C₀ from le_max_left ..) vp,
    mul_le_mul_of_nonneg_right (show Q₀≤C₀ from le_max_right ..) vp]
end KS.Stability
