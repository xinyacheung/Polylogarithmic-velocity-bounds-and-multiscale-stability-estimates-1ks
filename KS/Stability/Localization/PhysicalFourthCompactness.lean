import KS.Stability.Localization.CompactFourthPullback
import KS.Stability.Localization.PhysicalMollificationModulus
import KS.Stability.Localization.PhysicalMollificationError
import KS.Stability.Localization.RectangleMemFourth
open Set MeasureTheory SchwartzMap Filter
open scoped NNReal ENNReal ContDiff Topology BoundedContinuousFunction
namespace KS.Stability
local instance : Fact (1≤(4:ℝ≥0∞)) := ⟨by norm_num⟩
/-- Actual hyperbolic compactness up to the final time in the spacetime
integral. At each fixed tolerance, the increment estimate need only hold
eventually on one genuine positive shift band. -/
theorem local_physical_fourth_compactness (φ : ℕ → H1) (realφ : ∀ n,star (h1ToL2 (φ n))=h1ToL2 (φ n))
    (p epoch x₀ r L : ℕ → ℝ) (a b M : ℝ) (ab : a≤b) (hM : 0≤M)
    (lp : ∀ n,0<L n) (pos : ∀ n t,t∈Icc a b → 0<epoch n+(r n)^4*(L n*t))
    (nv : ∀ n,|((L n)^3)⁻¹|≤1) (ep : ∀ n,|(r n)^2/L n|≤1) :
    let U := fun n => finiteProtectedHLSlowVelocity (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (-(1/2):ℝ) (1/2)))
    (∀ n t,t∈Icc a b → (∫ y in (-1:ℝ)..1,(U n t y)^2)≤M) →
    (∀ ε : ℝ,0<ε → ∃ l : ℝ,0<l ∧ 2*l<1/2 ∧ ∀ᶠ n in atTop,∀ h∈Icc l (2*l),
      (∫ t in a..b,∫ x in (-(1/2):ℝ)..1/2,(U n t (x+h)-U n t x)^4)≤ε^4/2) →
    ∃ (w : Lp ℝ 4 μ) (sub : ℕ→ℕ),StrictMono sub ∧
      Tendsto (fun n => ∫ z,(U (sub n) z.1 z.2-w z)^4 ∂μ) atTop (𝓝 0) := by
  intro U μ mass inc
  let outer := Icc (-1:ℝ) 1
  let I := Icc a b
  let J := Icc (-(1/2):ℝ) (1/2)
  have jj : (-(1/2):ℝ)≤1/2 := by norm_num
  have subbox : J⊆outer := Icc_subset_Icc (by norm_num) (by norm_num)
  have cu (n : ℕ) : ContinuousOn (Function.uncurry (U n)) (I ×ˢ outer) := by
    simpa only [Function.uncurry_def,iteratedDeriv_zero] using finite_HL_joint_slow_jet (φ n) (realφ n) (p:=p n) (x₀:=x₀ n) (l:=(-1:ℝ)) (h:=1) (pos n) 0 (by decide)
  have mem (n : ℕ) : MemLp (Function.uncurry (U n)) 4 μ :=
    local_rectangle_mem_fourth _ _ _ _ _ ab jj ((cu n).mono (prod_mono (Subset.rfl) subbox))
  let u := fun n => (mem n).toLp (Function.uncurry (U n))
  let π : C(ℝ × ℝ, I × J) := ⟨fun z => (projIcc a b ab z.1,projIcc _ _ jj z.2),
    (continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)⟩
  let : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp⟩
  let : IsFiniteMeasure μ := by dsimp only [μ]; infer_instance
  have loc : ∀ᵐ z ∂μ,z.1∈I ∧ z.2∈J := by
    dsimp only [μ]; rw [Measure.prod_restrict,←Measure.volume_eq_prod]
    exact (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono (fun z hz => ⟨mem_Icc_of_Ioc hz.1,mem_Icc_of_Ioc hz.2⟩)
  obtain ⟨w,sub,mono,con⟩ := local_compact_fourth_pullback μ π u (by
    intro ε hp
    obtain ⟨l,hl,small,fee⟩ := inc ε hp
    obtain ⟨k,P,D₀,hP,_,ck,_,supp,hSupp,density,_⟩ := local_smooth_band_kernel l hl
    let : IsProbabilityMeasure P := hP
    obtain ⟨D,hd,rule⟩ := local_physical_mollification_modulus k l hl small ck supp
    let S := fun n t c => ∫ y in (-1:ℝ)..1,k (y-c)*U n t y
    let v := fun n (z : I × J) => S n z.1.val z.2.val
    let K := (6*D*(2+M)).toNNReal
    have coeff : 0≤6*D*(2+M) := by positivity
    have both n := rule (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n) a b M (lp n) ab (pos n) (nv n) (ep n) (mass n)
    have lip (n : ℕ) : LipschitzWith K (v n) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      have price := (both n x.1.val x.1.property y.1.val y.1.property x.2.val x.2.property y.2.val y.2.property).2
      have X : |x.1.val-y.1.val|≤dist x y := le_max_left .. 
      have Y : |x.2.val-y.2.val|≤dist x y := le_max_right ..
      change |v n x-v n y|≤(K:ℝ)*dist x y
      rw [show (K:ℝ)=6*D*(2+M) from Real.coe_toNNReal _ coeff]
      change |v n x-v n y|≤_ at price
      nlinarith only [price,mul_le_mul_of_nonneg_left (add_le_add X Y) (show 0≤3*D*(2+M) by positivity)]
    let V := fun n => BoundedContinuousFunction.mkOfCompact (⟨v n,(lip n).continuous⟩ : C(I × J,ℝ))
    refine ⟨V,K,D*(2+M),lip,?_,?_⟩
    · intro n z
      exact (both n z.1.val z.1.property z.1.val z.1.property z.2.val z.2.property z.2.val z.2.property).1
    · filter_upwards [fee] with n hn
      have P₀ := local_physical_mollification_error (U n) a b l (ε^4/2) ab hl small (cu n) k P supp hSupp density hn
      have eq : (fun z => (u n z-V n (π z))^4)=ᵐ[μ](fun z => (U n z.1 z.2-S n z.1 z.2)^4) := by
        filter_upwards [loc,(mem n).coeFn_toLp] with z hz hz'
        change u n z=U n z.1 z.2 at hz'
        dsimp only [V,BoundedContinuousFunction.mkOfCompact_apply,v,π,ContinuousMap.coe_mk]
        rw [projIcc_of_mem ab hz.1,projIcc_of_mem jj hz.2,hz']
      rw [integral_congr_ae eq]
      exact P₀.trans_lt (by linarith only [pow_pos hp 4]))
  refine ⟨w,sub,mono,?_⟩
  have result := (tendsto_iff_dist_tendsto_zero.mp con).pow 4
  have eq (n : ℕ) : dist (u (sub n)) w^4=(∫ z,(U (sub n) z.1 z.2-w z)^4 ∂μ) := by
    rw [local_fourth_distance]
    apply integral_congr_ae
    filter_upwards [(mem (sub n)).coeFn_toLp] with z hz
    rw [show u (sub n) z=U (sub n) z.1 z.2 from hz]
  simpa only [Function.comp_apply,eq,zero_pow (by decide : (4:ℕ)≠0)] using result

end KS.Stability
