import KS.Stability.Localization.EntropyPositiveError
import KS.Stability.Localization.MassPhysicalBalance
import KS.Stability.Localization.DissipationPhysical
open Set MeasureTheory SchwartzMap Filter
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Tested entropy identity for the actual hyperbolic solution on a finite
positive-time rectangle, with zero temporal and spatial test faces. -/
theorem local_mass_physical_error (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch x₀ r L a b : ℝ) (lp : 0<L) (ab : a≤b)
    (pos : ∀ s∈Icc a b,0<epoch+r^4*(L*s))
    (K : ℕ → ℝ → ℝ → ℝ) (Kt : ℝ → ℝ → ℝ)
    (cK : ∀ i≤4,ContinuousOn (Function.uncurry (K i)) (Icc a b ×ˢ Icc (-1:ℝ) 1))
    (cKt : ContinuousOn (Function.uncurry Kt) (Icc a b ×ˢ Icc (-1:ℝ) 1))
    (kdx : ∀ i<4,∀ t∈Icc a b,∀ y∈Icc (-1:ℝ) 1,HasDerivAt (K i t) (K (i+1) t y) y)
    (kdt : ∀ t∈Icc a b,∀ y∈Icc (-1:ℝ) 1,HasDerivAt (fun z => K 0 z y) (Kt t y) t)
    (walls : ∀ i<4,∀ t∈Icc a b,K i t (-1)=0 ∧ K i t 1=0)
    (faces : ∀ y,K 0 b y=0 ∧ K 0 a y=0) (M A : ℝ) (hM : 0≤M)
    (test : ∀ t∈Icc a b,∀ y∈Icc (-1:ℝ) 1, |K 2 t y|≤M ∧ |K 4 t y|≤M) :
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let ν := (L^3)⁻¹
    let η := r^2/L
    (∫ t in a..b,∫ y in (-1:ℝ)..1,1+(U t y)^2)≤A →
    |∫ t in a..b,∫ y in (-1:ℝ)..1,K 1 t y*(U t y)^2/2+Kt t y*U t y|≤M*(ν+η)*A := by
  intro U ν η budget
  let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (-1:ℝ) 1))
  let S := Icc a b ×ˢ Icc (-1:ℝ) 1
  have lr : (-1:ℝ)≤1 := by norm_num
  have cu : ContinuousOn (fun z : ℝ × ℝ => U z.1 z.2) S := by
    simpa only [iteratedDeriv_zero] using finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀) (l:=(-1:ℝ)) (h:=1) pos 0 (by decide)
  have ck (i : ℕ) (hi : i≤4) : ContinuousOn (fun z : ℝ × ℝ => K i z.1 z.2) S := cK i hi
  let E := fun t y => (ν*K 4 t y+η*K 2 t y)*U t y
  let O := fun t y => K 1 t y*(U t y)^2/2+Kt t y*U t y
  let N := fun t y => 1+(U t y)^2
  have ce : ContinuousOn (Function.uncurry E) S :=
    (((continuousOn_const (c:=ν)).mul (ck 4 (by decide))).add ((continuousOn_const (c:=η)).mul (ck 2 (by decide)))).mul cu
  have co : ContinuousOn (Function.uncurry O) S := (((ck 1 (by decide)).mul (cu.pow 2)).div_const 2).add (cKt.mul cu)
  have cn : ContinuousOn (Function.uncurry N) S := continuousOn_const.add (cu.pow 2)
  have pack (f : ℝ→ℝ→ℝ) (cf : ContinuousOn (Function.uncurry f) S) :=
    finite_HL_rectangle_integrals ab lr f cf
  obtain ⟨Ie,_,_,PE⟩ := pack E ce
  obtain ⟨Io,_,_,PO⟩ := pack O co
  obtain ⟨In,_,_,PN⟩ := pack N cn
  obtain ⟨_,_,_,PB⟩ := pack (fun t y => -E t y+O t y) (ce.neg.add co)
  have box : ∀ᵐ z ∂μ,z.1∈Icc a b ∧ z.2∈Icc (-1:ℝ) 1 := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).2 
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact ⟨⟨ht.1.le,ht.2⟩,⟨hy.1.le,hy.2⟩⟩
  have nv : 0≤ν := inv_nonneg.mpr (pow_nonneg lp.le _)
  have ep : 0≤η := div_nonneg (sq_nonneg r) lp.le
  let C := M*(ν+η)
  have dom : ∀ᵐ z ∂μ,|E z.1 z.2|≤C*N z.1 z.2 := box.mono fun z hz => by
    obtain ⟨B,D⟩ := test _ hz.1 _ hz.2
    have X := mul_le_mul_of_nonneg_left D nv
    have Y := mul_le_mul_of_nonneg_left B ep
    have p : |ν*K 4 z.1 z.2+η*K 2 z.1 z.2|≤C := by
      calc _ ≤ |ν*K 4 z.1 z.2|+|η*K 2 z.1 z.2| := abs_add_le ..
           _ ≤ _ := by dsimp only [C]; simp only [abs_mul,abs_of_nonneg nv,abs_of_nonneg ep]; linarith
    have ux (x : ℝ) : |x|≤1+x^2 := by nlinarith only [sq_nonneg (|x|-1),sq_abs x,sq_nonneg x]
    dsimp only [E,N]; rw [abs_mul]
    exact mul_le_mul p (ux _) (abs_nonneg _) (mul_nonneg hM (add_nonneg nv ep))
  have H := integral_mono_ae Ie.abs (In.const_mul C) dom
  rw [integral_const_mul] at H
  have pay := H.trans (mul_le_mul_of_nonneg_left (PN.trans_le budget) (mul_nonneg hM (add_nonneg nv ep)))
  have Lw := local_mass_physical_balance φ hφ p epoch x₀ r L a b lp ab pos K Kt cK cKt kdx kdt walls faces
  have tiled : (∫ t in a..b,∫ y in (-1:ℝ)..1,-E t y+O t y)=0 := by
    simpa only [E,O,U,ν,η,neg_mul,add_assoc] using Lw
  change (∫ z,-Function.uncurry E z+Function.uncurry O z ∂μ)=_ at PB
  have negI : Integrable (fun z => -Function.uncurry E z) μ := Ie.neg
  rw [integral_add negI Io,integral_neg,tiled] at PB
  have exactE : (∫ z,Function.uncurry O z ∂μ)=∫ z,Function.uncurry E z ∂μ := by linarith only [PB]
  rw [←PO]
  change |∫ z,Function.uncurry O z ∂μ|≤_
  rw [exactE]
  have normB := norm_integral_le_integral_norm (μ:=μ) (Function.uncurry E)
  simp only [Real.norm_eq_abs] at normB
  exact normB.trans pay

end KS.Stability

