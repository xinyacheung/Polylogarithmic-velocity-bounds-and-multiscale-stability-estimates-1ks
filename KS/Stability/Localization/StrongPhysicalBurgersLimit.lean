import KS.Stability.Localization.PhysicalBurgersLimit
import KS.Stability.Localization.BurgersTestIntegrable
import KS.Stability.Localization.EntropyPhysicalError
import KS.Stability.Localization.MassPhysicalError
import KS.Stability.Localization.BurgersTestedFluxes
open Set MeasureTheory SchwartzMap Filter
open scoped Topology
namespace KS.Stability
/-- One compactly supported time-dependent smooth test in the actual
vanishing-regularization sequence. The two conclusions are distributional
conservation and the signed quadratic entropy inequality for the same limit. -/
theorem local_strong_physical_burgers_limit (φ : ℕ → H1) (realφ : ∀ n,star (h1ToL2 (φ n))=h1ToL2 (φ n))
    (p epoch x₀ r L σ : ℕ → ℝ) (a b M A : ℝ) (ab : a≤b) (hM : 0≤M)
    (lp : ∀ n,0<L n) (hs : ∀ n,0<σ n) (sq : ∀ n,((L n)^3)⁻¹=(σ n)^2)
    (pos : ∀ n s,s∈Icc a b → 0<epoch n+(r n)^4*(L n*s))
    (sn : Tendsto σ atTop (𝓝 0)) (ratio : Tendsto (fun n => ((r n)^2/L n)/σ n) atTop (𝓝 0))
    (K : ℕ → ℝ → ℝ → ℝ) (Kt : ℝ → ℝ → ℝ)
    (cK : ∀ i≤4,ContinuousOn (Function.uncurry (K i)) (Icc a b ×ˢ Icc (-1:ℝ) 1))
    (cKt : ContinuousOn (Function.uncurry Kt) (Icc a b ×ˢ Icc (-1:ℝ) 1))
    (kdx : ∀ i<4,∀ t∈Icc a b,∀ y∈Icc (-1:ℝ) 1,HasDerivAt (K i t) (K (i+1) t y) y)
    (kdt : ∀ t∈Icc a b,∀ y∈Icc (-1:ℝ) 1,HasDerivAt (fun z => K 0 z y) (Kt t y) t)
    (walls : ∀ i<4,∀ t∈Icc a b,K i t (-1)=0 ∧ K i t 1=0)
    (faces : ∀ y,K 0 b y=0 ∧ K 0 a y=0)
    (test : ∀ t∈Icc a b,∀ y∈Icc (-1:ℝ) 1,0≤K 0 t y ∧ K 0 t y≤M ∧ |K 2 t y|≤M ∧ |K 4 t y|≤M) :
    let U := fun n => finiteProtectedHLSlowVelocity (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    let obs := fun (i : ℕ) (v : ℝ → ℝ → ℝ) => ∫ t in a..b,∫ y in (-1:ℝ)..1,
      K 1 t y*(v t y)^(i+1)/(i+1)+Kt t y*(v t y)^i/i
    (∀ n,(∫ t in a..b,∫ y in (-1:ℝ)..1,1+(U n t y)^2)≤A) →
    (∀ n,(∫ t in a..b,∫ y in (-1:ℝ)..1,(U n t y)^2+(σ n)^2*(iteratedDeriv 2 (U n t) y)^2)≤A) →
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (-1:ℝ) 1))
    ∀ w : ℝ → ℝ → ℝ, AEStronglyMeasurable (Function.uncurry w) μ →
      Integrable (fun z => (w z.1 z.2)^4) μ →
      (∀ n,Integrable (fun z => (U n z.1 z.2-w z.1 z.2)^4) μ) →
      Tendsto (fun n => ∫ z,(U n z.1 z.2-w z.1 z.2)^4 ∂μ) atTop (𝓝 0) →
      obs 1 w=0 ∧ 0≤obs 2 w := by
  intro U obs mass bending μ w wm wi ei err
  have base := local_physical_burgers_limit φ realφ p epoch x₀ r L σ a b M A ab hM lp hs sq pos sn ratio
    K Kt cK cKt kdx kdt walls faces test mass bending w
  apply base
  let S := Icc a b ×ˢ Icc (-1:ℝ) 1
  have lr : (-1:ℝ)≤1 := by norm_num
  have pack (f : ℝ→ℝ→ℝ) (cf : ContinuousOn (Function.uncurry f) S) :=
    finite_HL_rectangle_integrals ab lr f cf
  obtain ⟨KI,_,_,_⟩ := pack (K 1) (cK 1 (by decide))
  obtain ⟨TI,_,_,_⟩ := pack Kt cKt
  have ck : ContinuousOn (fun z : ℝ × ℝ => K 1 z.1 z.2) S := cK 1 (by decide)
  have ct : ContinuousOn (fun z : ℝ × ℝ => Kt z.1 z.2) S := cKt
  obtain ⟨D,hD⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image (ck.abs.add ct.abs)
  let N := max 0 D
  have NN : 0≤N := le_max_left ..
  have box : ∀ᵐ z ∂μ,z.1∈Icc a b ∧ z.2∈Icc (-1:ℝ) 1 := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Icc)).2
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact ⟨⟨ht.1.le,ht.2⟩,⟨hy.1.le,hy.2⟩⟩
  have cap : ∀ᵐ z ∂μ,|Function.uncurry (K 1) z|≤N ∧ |Function.uncurry Kt z|≤N := box.mono fun z hz => by
    have H := (hD ⟨z,hz,rfl⟩).trans (le_max_right 0 D)
    change |K 1 z.1 z.2|+|Kt z.1 z.2|≤N at H
    constructor <;> dsimp only [Function.uncurry_def] <;> linarith only [H,abs_nonneg (K 1 z.1 z.2),abs_nonneg (Kt z.1 z.2)]
  intro i hi
  let F := fun (v : ℝ → ℝ → ℝ) (z : ℝ × ℝ) => K 1 z.1 z.2*(v z.1 z.2)^(i+1)/(i+1)+Kt z.1 z.2*(v z.1 z.2)^i/i
  have ii : Integrable (F w) μ := local_burgers_test_integrable μ (Function.uncurry w)
    (Function.uncurry (K 1)) (Function.uncurry Kt) N wm KI.aestronglyMeasurable TI.aestronglyMeasurable wi NN cap i hi
  have ui (n : ℕ) : Integrable (F (U n)) μ := by
    have cu : ContinuousOn (fun z : ℝ × ℝ => U n z.1 z.2) S := by
      simpa only [iteratedDeriv_zero] using finite_HL_joint_slow_jet (φ n) (realφ n) (p:=p n) (x₀:=x₀ n) (l:=(-1:ℝ)) (h:=1) (pos n) 0 (by decide)
    apply (pack (fun s y => F (U n) (s,y)) ?_).1
    have A₁ := (ck.mul (cu.pow (i+1))).div_const ((i:ℝ)+1)
    have A₂ := (ct.mul (cu.pow i)).div_const (i:ℝ)
    apply (A₁.add A₂).congr
    rintro ⟨s,y⟩ _; rfl
  have P := local_burgers_tested_fluxes μ (fun n => Function.uncurry (U n)) (Function.uncurry w)
    (Function.uncurry (K 1)) (Function.uncurry Kt) N NN cap wi ei err i hi ui ii
  have changeBox (v : ℝ → ℝ → ℝ) (I : Integrable (F v) μ) : (∫ z,F v z ∂μ)=obs i v := by
    rw [integral_prod _ I]
    dsimp only [obs]; simp only [intervalIntegral.integral_of_le ab,intervalIntegral.integral_of_le lr]; rfl
  change Tendsto (fun n => ∫ z,F (U n) z ∂μ) atTop (𝓝 (∫ z,F w z ∂μ)) at P
  simp only [fun n => changeBox (U n) (ui n),changeBox w ii] at P
  exact P

end KS.Stability

