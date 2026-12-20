import KS.Stability.JointWalls.TrueFootCharge
import KS.Stability.JointWalls.PressureSplit
import KS.Stability.Estimates.StoppedDeepCurvatureBudget
import KS.Stability.Estimates.ProtectedActualFootError
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- A fixed amplitude prefix and its actual foot sources bound the
pressure part of the forward shell. The geometry and material signs
remain explicit, including in the positive-time closed ancestor layers. -/
theorem actual_forward_protected_signed_pressure {a g : ℝ} (ha : 0<a) (hg : 0<g ∧ g<1) :
    ∃ C m : ℝ,1≤C ∧ 1<m ∧ ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) (t l w E₀ k : ℝ) (Y : ℝ → ℝ),
      let V := scaleAmplitude V₀ g n
      0<t → 0<w → 1≤V₀ → m≤V → 1≤k → k^3=2*V → 0≤E₀ →
      (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+a))) →
      (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) →
      (∀ i,t∈Icc (j i).a (j i).b) →
      (∀ x∈Ioo l (l+w),∃ p₀,ProtectedActualFootPast φ hφ p₀ t x V) →
      (∀ x∈Ioo l (l+w),∀ i,
        let z := x-(j i).speed*(t-(j i).epoch)
        |physicalKSHeightLinearTerm φ hφ t ((j i).finiteLeft t z+(j i).speed*(t-(j i).epoch))|≤E₀ ∧
        |physicalKSHeightLinearTerm φ hφ t ((j i).finiteRight t z+(j i).speed*(t-(j i).epoch))|≤E₀) →
      MemLp Y 2 volume → (∀ x,x∉Ioo l (l+w) → Y x=0) →
      let G := fun x => ∑ i,(j i).θ/2*((j i).observedGeometry 0 0 t x)
      let D := fun x => ∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
      (∫ x,physicalFiniteSignedWeakPressure j 0 0 (t,x)*(Y x)^2)≤
        -(∫ x,D x*(Y x)^2)/4-(∫ x,G x*(Y x)^2)+(C+E₀)*(k^4*(∫ x,(Y x)^2)) := by
  obtain ⟨Q,hQ,Jet⟩ := physicalKS_four_local_jets_of_amplitude_protected_past
  obtain ⟨K,hK,Lin⟩ := physicalKS_protected_foot_linear_error
  obtain ⟨m,hm,Small⟩ := stopped_deep_curvature_budget ha hg
  obtain ⟨m',hm',Fee⟩ := joint_wall_true_foot_charge ha hg
  refine ⟨Q+K,max m m',by linarith only [hQ,hK],hm.trans_le (le_max_left ..),?_⟩
  intro V₀ n φ hφ j t l w E₀ k Y V ht _hw h0 hV hk amp e0 θ cap times past feet NY out G D
  have hmV : m≤V := (le_max_left ..).trans hV
  have hm'V : m'≤V := (le_max_right ..).trans hV
  have v1 : 1≤V := hm.le.trans hmV
  have vn : 0<V := zero_lt_one.trans_le v1
  let U := physicalKSHeightSlope φ hφ t
  let e := physicalKSHeightLinearTerm φ hφ t
  let T := ∑ i,(j i).θ
  have wt (i : Fin (n+1)) : 0≤(j i).θ := by
    rw [θ]
    exact Real.rpow_nonneg ((zero_lt_one.trans hm).le.trans
      (scaleAmplitude_prefix_ge h0 hg hmV i.val (Nat.le_of_lt_succ i.isLt))) _
  have tp : 0≤T/2 := div_nonneg (Finset.sum_nonneg (fun i _ => wt i)) (by norm_num)
  have st : T/2≤V^(-2/3-a) := by
    have B : T≤2*V^(-2/3-a) := (Small V₀ n φ hφ j h0 hmV θ cap).1
    linarith only [B]
  have qcap (x : ℝ) (hx : x∈Ioo l (l+w)) : |deriv U x|≤Q*V^(4/3:ℝ) := by
    obtain ⟨p,hV1,hPast,hAmp⟩ := past x hx
    simpa only [U,iteratedDeriv_one,Nat.cast_one,show (1+(1:ℝ)/3)=4/3 by norm_num] using
      Jet φ hφ p t x V hV1 hPast hAmp 1 (by norm_num)
  have ecap (x : ℝ) (hx : x∈Ioo l (l+w)) : |-e x|≤K*V^2 := by
    obtain ⟨p,hp⟩ := past x hx
    simpa only [e,abs_neg,sub_zero,one_mul,zero_mul,add_zero] using
      Lin φ hφ t x x p p V 0 hp hp le_rfl zero_le_one
  have eC : Continuous e := by
    change Continuous ((fun p : ℝ × ℝ => physicalKSHeightLinearTerm φ hφ p.1 p.2) ∘ (fun x : ℝ => (t,x)))
    exact (physicalKSHeightLinearTerm_continuousOn_positive φ hφ).comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,mem_univ _⟩)
  obtain ⟨If,pf⟩ := Fee V₀ n φ hφ j t l w E₀ Y NY out h0 hm'V e0 θ cap feet
  obtain ⟨_,split⟩ := joint_wall_pressure_split_of_integrable j t l w ht times Y NY out If
  have pq := (joint_wall_protected_moment NY (measurable_deriv U) out qcap).2
  obtain ⟨_,pe⟩ := joint_wall_protected_moment NY eC.measurable.neg out ecap
  have eqe : (∫ x,-e x*(Y x)^2) = -(∫ x,e x*(Y x)^2) := by
    simp only [neg_mul,integral_neg]
  change (∫ x,-e x*(Y x)^2)≤_ at pe
  rw [eqe] at pe
  let N := ∫ x,(Y x)^2
  have N0 : 0≤N := integral_nonneg (fun _ => sq_nonneg _)
  have big : V^(4/3:ℝ)≤k^4 := by
    have H := Real.rpow_le_rpow vn.le (show V≤k^3 by linarith only [amp,vn]) (by norm_num : (0:ℝ)≤4/3)
    rw [←Real.rpow_natCast_mul (zero_le_one.trans hk),show (3:ℕ)*(4/3:ℝ)=4 by norm_num] at H
    exact H.trans_eq (Real.rpow_natCast k 4)
  have low : V^(-2/3-a)≤k^4 := (Real.rpow_le_one_of_one_le_of_nonpos v1 (by linarith only [ha])).trans (one_le_pow₀ hk)
  have equ : V^(-2/3-a)*V^2=V^(4/3-a:ℝ) := by
    rw [←Real.rpow_natCast V 2,←Real.rpow_add vn]
    congr 1
    push_cast
    ring
  have ex : V^(-2/3-a)*V^2≤k^4 := by
    rw [equ]
    exact (Real.rpow_le_rpow_of_exponent_le v1 (by linarith only [ha] : 4/3-a≤4/3)).trans big
  change _≤-((∫ x,D x*(Y x)^2))/4-(∫ x,G x*(Y x)^2)+(Q+K+E₀)*(k^4*N)
  change (∫ x,physicalFiniteSignedWeakPressure j 0 0 (t,x)*(Y x)^2)=
    (∫ x,deriv U x*(Y x)^2)/2 - (T/2)*(∫ x,e x*(Y x)^2)+
    (∫ x,(∑ i,(j i).θ/2*(j i).observedFootError 0 0 (t,x))*(Y x)^2)-
    (∫ x,G x*(Y x)^2)-(∫ x,D x*(Y x)^2)/4 at split
  rw [split]
  change (∫ x,deriv U x*(Y x)^2)≤Q*V^(4/3:ℝ)*N at pq
  change -(∫ x,e x*(Y x)^2)≤K*V^2*N at pe
  have boundQ := pq.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left big (zero_le_one.trans hQ)) N0)
  have boundE : (T/2)*(-(∫ x,e x*(Y x)^2))≤K*k^4*N := calc
    _ ≤ (T/2)*(K*V^2*N) := mul_le_mul_of_nonneg_left pe tp
    _ ≤ V^(-2/3-a)*(K*V^2*N) := mul_le_mul_of_nonneg_right st (by positivity)
    _ = K*(V^(-2/3-a)*V^2)*N := by ring
    _ ≤ K*k^4*N := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ex (zero_le_one.trans hK)) N0
  have boundF := pf.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left low e0) N0)
  have q0 : 0≤Q*k^4*N := by positivity
  nlinarith only [boundQ,boundE,boundF,q0]
end KS.Stability
