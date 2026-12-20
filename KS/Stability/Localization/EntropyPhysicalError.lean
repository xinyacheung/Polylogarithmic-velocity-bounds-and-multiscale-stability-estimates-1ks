import KS.Stability.Localization.EntropyPositiveError
import KS.Stability.Localization.EntropyPhysicalBalance
import KS.Stability.Localization.DissipationPhysical
open Set MeasureTheory SchwartzMap Filter
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Tested entropy identity for the actual hyperbolic solution on a finite
positive-time rectangle, with zero temporal and spatial test faces. -/
theorem local_entropy_physical_error (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch x₀ r L a b : ℝ) (lp : 0<L) (ab : a≤b)
    (pos : ∀ s∈Icc a b,0<epoch+r^4*(L*s))
    (K : ℕ → ℝ → ℝ → ℝ) (Kt : ℝ → ℝ → ℝ)
    (cK : ∀ i≤4,ContinuousOn (Function.uncurry (K i)) (Icc a b ×ˢ Icc (-1:ℝ) 1))
    (cKt : ContinuousOn (Function.uncurry Kt) (Icc a b ×ˢ Icc (-1:ℝ) 1))
    (kdx : ∀ i<4,∀ t∈Icc a b,∀ y∈Icc (-1:ℝ) 1,HasDerivAt (K i t) (K (i+1) t y) y)
    (kdt : ∀ t∈Icc a b,∀ y∈Icc (-1:ℝ) 1,HasDerivAt (fun z => K 0 z y) (Kt t y) t)
    (walls : ∀ i<4,∀ t∈Icc a b,K i t (-1)=0 ∧ K i t 1=0)
    (faces : ∀ y,K 0 b y=0 ∧ K 0 a y=0) (σ M A : ℝ) (hs : 0<σ)
    (sq : (L^3)⁻¹=σ^2) (hM : 0≤M)
    (test : ∀ t∈Icc a b,∀ y∈Icc (-1:ℝ) 1,0≤K 0 t y ∧ K 0 t y≤M ∧ |K 2 t y|≤M ∧ |K 4 t y|≤M) :
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let d := fun t => iteratedDeriv 2 (U t)
    let η := r^2/L
    (∫ t in a..b,∫ y in (-1:ℝ)..1,(U t y)^2+σ^2*(d t y)^2)≤A →
    -(M*(2*σ+η/σ+σ^2)*A)≤∫ t in a..b,∫ y in (-1:ℝ)..1,K 1 t y*(U t y)^3/3+Kt t y*(U t y)^2/2 := by
  intro U d η budget
  let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (-1:ℝ) 1))
  let S := Icc a b ×ˢ Icc (-1:ℝ) 1
  have lr : (-1:ℝ)≤1 := by norm_num
  have cu : ContinuousOn (fun z : ℝ × ℝ => U z.1 z.2) S := by
    simpa only [iteratedDeriv_zero] using finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀) (l:=(-1:ℝ)) (h:=1) pos 0 (by decide)
  have cd : ContinuousOn (fun z : ℝ × ℝ => d z.1 z.2) S :=
    finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀) (l:=(-1:ℝ)) (h:=1) pos 2 (by decide)
  have ck (i : ℕ) (hi : i≤4) : ContinuousOn (fun z : ℝ × ℝ => K i z.1 z.2) S := cK i hi
  let E := fun t y => -σ^2*K 0 t y*(d t y)^2-(2*σ^2*K 2 t y+η*K 0 t y)*U t y*d t y+σ^2*K 4 t y*(U t y)^2/2
  let O := fun t y => K 1 t y*(U t y)^3/3+Kt t y*(U t y)^2/2
  let N := fun t y => (U t y)^2+σ^2*(d t y)^2
  have ce : ContinuousOn (Function.uncurry E) S := by
    have X := ((continuousOn_const (c:= -σ^2)).mul (ck 0 (by decide))).mul (cd.pow 2)
    have Y := ((((continuousOn_const (c:=2*σ^2)).mul (ck 2 (by decide))).add ((continuousOn_const (c:=η)).mul (ck 0 (by decide)))).mul cu).mul cd
    exact (X.sub Y).add ((((continuousOn_const (c:=σ^2)).mul (ck 4 (by decide))).mul (cu.pow 2)).div_const 2)
  have co : ContinuousOn (Function.uncurry O) S := (((ck 1 (by decide)).mul (cu.pow 3)).div_const 3).add ((cKt.mul (cu.pow 2)).div_const 2)
  have cn : ContinuousOn (Function.uncurry N) S := (cu.pow 2).add (continuousOn_const.mul (cd.pow 2))
  have pack (f : ℝ→ℝ→ℝ) (cf : ContinuousOn (Function.uncurry f) S) :=
    finite_HL_rectangle_integrals ab lr f cf
  obtain ⟨Ie,_,_,PE⟩ := pack E ce
  obtain ⟨Io,_,_,PO⟩ := pack O co
  obtain ⟨In,_,_,PN⟩ := pack N cn
  obtain ⟨_,_,_,PB⟩ := pack (fun t y => E t y+O t y) (ce.add co)
  have box : ∀ᵐ z ∂μ,z.1∈Icc a b ∧ z.2∈Icc (-1:ℝ) 1 := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).2 
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact ⟨⟨ht.1.le,ht.2⟩,⟨hy.1.le,hy.2⟩⟩
  have H := local_entropy_positive_error μ (Function.uncurry U) (Function.uncurry d)
    (Function.uncurry (K 0)) (Function.uncurry (K 2)) (Function.uncurry (K 4)) σ η M A hs
    (div_nonneg (sq_nonneg r) lp.le) hM (box.mono (fun z hz => test _ hz.1 _ hz.2)) In (PN.trans_le budget) Ie
  have L := local_entropy_physical_balance φ hφ p epoch x₀ r L a b lp ab pos K Kt cK cKt kdx kdt walls faces
  rw [sq] at L
  have tiled : (∫ t in a..b,∫ y in (-1:ℝ)..1,E t y+O t y)=0 := by
    simpa only [E,O,d,U,η,add_assoc] using L
  change (∫ z,Function.uncurry E z+Function.uncurry O z ∂μ)=_ at PB
  rw [integral_add Ie Io,tiled] at PB
  change (∫ z,Function.uncurry E z ∂μ)≤_ at H
  change (∫ z,Function.uncurry E z ∂μ)+(∫ z,Function.uncurry O z ∂μ)=0 at PB
  rw [←PO]
  change -(M*(2*σ+η/σ+σ^2)*A)≤∫ z,Function.uncurry O z ∂μ
  linarith only [PB,H]

end KS.Stability

