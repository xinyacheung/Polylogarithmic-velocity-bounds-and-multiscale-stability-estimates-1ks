import KS.Stability.FiniteIntervals.HLContactCovarianceGeometry
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
theorem finite_HL_actual_covariance_budget (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p epoch x₀ r L temp t y m₀ D ρ w E : ℝ} (hL : 0<L) (hE : 0≤E) (hρ : 0<ρ)
    (hw : 0<w) (hp : 0<temp) (mb : |m₀|≤1)
    (htime : ∀ s∈Icc (t-3*w) (t+3*w),0<epoch+r^4*(L*s)) :
    let F := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let ψ := hLCapTest (F t y) t y (-(m₀^2/2)-D) m₀ ρ
    let χ := hLCut t y w
    let W := fun z : ℝ × ℝ => finiteProtectedHLGibbsWeight ψ F χ temp z.1 z.2
    let ζ := fun z : ℝ × ℝ => Real.exp ((ψ z.1 z.2-F z.1 z.2)/temp)
    let e := fun s z => -(L^3)⁻¹*iteratedDeriv 3 (U s) z-(r^2/L)*deriv (U s) z
    let μ := (volume.restrict (Ioc (t-3*w) (t+3*w))).prod (volume.restrict (Ioc (y-3*w) (y+3*w)))
    let A := ∫ z,W z ∂μ
    let m := (∫ z,W z*U z.1 z.2 ∂μ)/A
    let V := (∫ z,W z*(U z.1 z.2-m)^2 ∂μ)/A
    let Ex := ∫ z,ζ z*deriv (χ z.1) z.2 ∂μ
    let Et := ∫ z,ζ z*deriv (fun s => χ s z.2) z.1 ∂μ
    (∀ s∈Icc (t-3*w) (t+3*w),∀ z∈Icc (y-3*w) (y+3*w), |U s z|≤1 ∧ |e s z|≤E) →
    0<A → 0<D → 6*w/ρ≤D/512 → temp*|Ex|/A≤D/512 → temp*|Et|/A≤D/512 →
    let psix := fun z : ℝ => m₀-2*(z-y)/ρ
    let k := fun z : ℝ × ℝ => (-(m₀^2/2)-D)-2*(z.1-t)/ρ+m*psix z.2-m^2/2
    let v := fun z : ℝ × ℝ => U z.1 z.2-m
    let cov := fun z => W z*(k z*((v z)^2-V)/2+(psix z.2-m)*(v z)^3/3)
    |m|≤1 ∧ 0≤V ∧ V≤4 ∧
    (∀ z∈Icc (t-3*w) (t+3*w) ×ˢ Icc (y-3*w) (y+3*w),|psix z.2-m|≤D ∧ |v z|≤2) ∧
    D≤D/4+V/2+|(∫ z,W z*e z.1 z.2 ∂μ)/A| ∧ (∫ z,cov z ∂μ)/A≤D*V/64 := by
  intro F U ψ χ W ζ e μ A m V Ex Et cap Ap hD narrow hX hT psix k v cov
  let S := Icc (t-3*w) (t+3*w) ×ˢ Icc (y-3*w) (y+3*w)
  have ab : t-3*w≤t+3*w := by linarith
  have lh : y-3*w≤y+3*w := by linarith
  have I (f : ℝ × ℝ → ℝ) (cf : ContinuousOn f S) : Integrable f μ :=
    (finite_HL_rectangle_integrals ab lh (Function.curry f) cf).1
  have ae : ∀ᵐ z ∂μ,z∈S := by
    dsimp only [μ]; rw [Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono
      (fun z hz => ⟨Ioc_subset_Icc_self hz.1,Ioc_subset_Icc_self hz.2⟩)
  obtain ⟨cψ,cχ,_,_,cχt,cχx⟩ := finite_HL_cap_test_continuous (F t y) t y (-(m₀^2/2)-D) m₀ ρ w hw
  have cF := finite_HL_joint_height φ hφ hL zero_le_one hE htime cap
  have cζ : ContinuousOn ζ S := Real.continuous_exp.comp_continuousOn ((cψ.continuousOn.sub cF).div_const temp)
  have cW : ContinuousOn W S := cζ.mul cχ.continuousOn
  have H (k) (hk : k≤4) := finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀) (l:=y-3*w) (h:=y+3*w) htime k hk
  have cU := H 0 (by decide)
  obtain ⟨mb,close,mean⟩ := finite_HL_actual_averaged_contact φ hφ hL hE hρ hw hp mb htime cap Ap
  have P := finite_HL_contact_covariance_geometry (t:=t) (y:=y) (q:= -(m₀^2/2)-D) hw hρ mb close narrow hX hD.le
  have vbd (z : ℝ × ℝ) (hz : z∈S) : |v z|≤2 := by
    apply (abs_sub _ _).trans; linarith [(cap z.1 hz.1 z.2 hz.2).1]
  have pos (z : ℝ × ℝ) : 0≤W z := mul_nonneg (Real.exp_pos _).le (mul_nonneg hLUnitBump.nonneg hLUnitBump.nonneg)
  have Vpos : 0≤V := div_nonneg (integral_nonneg (fun z => mul_nonneg (pos z) (sq_nonneg _))) Ap.le
  have cv : ContinuousOn v S := cU.sub continuousOn_const
  have h₂ := I _ (cW.mul (cv.pow 2))
  have Vsmall : V≤4 := by
    apply (div_le_iff₀ Ap).mpr
    rw [←integral_const_mul]
    apply integral_mono_ae h₂ ((I _ cW).const_mul 4)
    apply ae.mono; intro z hz
    have H := sq_le_sq' (abs_le.mp (vbd z hz)).1 (abs_le.mp (vbd z hz)).2
    calc _ ≤ W z*(2:ℝ)^2 := mul_le_mul_of_nonneg_left H (pos z)
         _ = _ := by ring
  have ck : Continuous k := by dsimp [k,psix]; fun_prop
  have cx : Continuous (fun z : ℝ × ℝ => psix z.2-m) := by dsimp [psix]; fun_prop
  have cCov : ContinuousOn cov S := cW.mul (((ck.continuousOn.mul ((cv.pow 2).sub continuousOn_const)).div_const 2).add
      ((cx.continuousOn.mul (cv.pow 3)).div_const 3))
  have C := finite_HL_covariance_price μ W v k (fun z => psix z.2-m)
    ((-(m₀^2/2)-D)+m*m₀-m^2/2) (D/256) (3*D/512)
    (I _ cW) h₂ (Eventually.of_forall pos) Ap (by positivity) (by positivity) (I _ cCov)
    (ae.mono fun z hz _ => ⟨vbd z hz,P z.1 hz.1 z.2 hz.2⟩)
  refine ⟨mb,Vpos,Vsmall,?_,?_,?_⟩
  · intro z hz
    exact ⟨(P z.1 hz.1 z.2 hz.2).2.trans (by linarith),vbd z hz⟩
  · rw [mul_add,add_div] at mean
    linarith
  · change (∫ z,cov z ∂μ)/A≤(D/256+2*(3*D/512)/3)*V at C
    linarith only [C,mul_nonneg hD.le Vpos]

end KS.Stability

