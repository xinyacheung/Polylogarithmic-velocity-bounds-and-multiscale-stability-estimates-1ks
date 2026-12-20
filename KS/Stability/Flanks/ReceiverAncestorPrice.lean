import KS.Stability.FiniteIntervals.HLUniformAncestorFootSource
import KS.Stability.FiniteIntervals.HLReceiverPointData
import KS.Stability.Estimates.StoppedDeepCurvatureBudget
import KS.Stability.JointWalls.PressureSplit
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem macro_flank_receiver_ancestor_price {κ d α : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤d) (budget : 4+κ<d*(κ/2000)) (ha : 0<α) :
    ∃ B m : ℝ,0≤B ∧ 1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (V₀ : ℝ) (n : ℕ),let A:=scaleAmplitude V₀ (κ/2000)
    let V:=A n
    1≤V₀ → m≤V → ∀ (p : (i : Fin (n+1))→HLProtectedReceiver φ hφ (A i.val) d α)
    (t x : ℝ),(∀ i,t∈Icc (p i).start (p i).finish) → (∀ i,|x-(p i).center t|≤3*(p i).width) →
    let j:=fun i=>(p i).layer
    let Δ:=∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
    physicalFiniteSignedWeakPressure j 0 0 (t,x)-deriv (physicalKSHeightSlope φ hφ t) x/2+Δ/4≤
      B*V^(4/3:ℝ) := by
  have hg : 0<κ/2000 ∧ κ/2000<1:=⟨by positivity,by linarith only [hk₁]⟩
  obtain ⟨m,hm,weights⟩:=stopped_deep_curvature_budget ha hg
  obtain ⟨E,ep,feet⟩:=finite_HL_uniform_ancestor_foot_source hk hk₁ D1 budget
  obtain ⟨C,c1,linear⟩:=physicalKS_protected_foot_linear_error
  refine ⟨E+C,m,by linarith only [ep,c1],hm,?_⟩
  intro φ hφ V₀ n A V h0 active p t x times near j Δ
  have amp (i : Fin (n+1)) : 1≤A i.val:=Real.one_le_rpow h0 (pow_nonneg (by linarith only [hg.2]) _)
  have V1 : 1≤V:=hm.le.trans active
  have vp:=zero_lt_one.trans_le V1
  let Θ:=∑ i,(j i).θ
  have θ (i : Fin (n+1)) : 0≤(j i).θ:=by rw [(p i).weight];exact Real.rpow_nonneg (zero_le_one.trans (amp i)) _
  have tp : 0≤Θ:=Finset.sum_nonneg (fun i _=>θ i)
  have wt (i : Fin (n+1)) : (j i).θ=(A i.val)^(-(2/3+α)):=by rw [(p i).weight];congr 1;ring
  have sum : Θ≤2*V^(-2/3-α):=(weights V₀ n φ hφ j h0 active wt (fun i=>(p i).amplitude.le)).1
  have past:=(finite_HL_receiver_point_data (p (Fin.last n)) V1 (times _) (near _)).2.2.1
  have lc:=linear φ hφ t x x (j (Fin.last n)).speed (j (Fin.last n)).speed V 0 past past le_rfl zero_le_one
  simp only [sub_zero,one_mul,zero_mul,add_zero] at lc
  have each (i : Fin (n+1)) : |(j i).observedFootError 0 0 (t,x)|≤E:=by
    let z:=x-(j i).speed*(t-(j i).epoch)
    let W:=(j i).finiteWeight t z
    let L:=physicalKSHeightLinearTerm φ hφ t ((j i).finiteLeft t z+(j i).speed*(t-(j i).epoch))
    let P:=physicalKSHeightLinearTerm φ hφ t ((j i).finiteRight t z+(j i).speed*(t-(j i).epoch))
    have Lb : |L|≤E:=feet (p i) (amp i) t (times i) x (near i) _ (by simp [j,z])
    have Pb : |P|≤E:=feet (p i) (amp i) t (times i) x (near i) _ (by simp [j,z])
    have w0 : 0≤W:=((j i).finiteWeight_mem t z).1
    have w1 : 0≤1-W:=sub_nonneg.mpr ((j i).finiteWeight_mem t z).2
    change |(j i).finiteFootSource t (x+0*(t-0)-(j i).speed*(t-(j i).epoch))|≤E
    simp only [zero_mul,add_zero]
    change |(1-W)*L+W*P|≤E
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg w0,abs_of_nonneg w1]
    linarith only [mul_le_mul_of_nonneg_left Lb w1,mul_le_mul_of_nonneg_left Pb w0]
  have foot : (∑ i,(j i).θ*(j i).observedFootError 0 0 (t,x))≤Θ*E:=by
    rw [show Θ*E=∑ i,(j i).θ*E from Finset.sum_mul ..]
    exact Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left ((le_abs_self _).trans (each i)) (θ i))
  have rad (f : ℝ×ℝ→ℝ) (a : ℝ) (z : ℝ×ℝ) : 0≤gapRayLength f a z:=Real.sSup_nonneg' ⟨0,Or.inl rfl,le_refl 0⟩
  have geom (i : Fin (n+1)) : 0≤(j i).observedGeometry 0 0 t x:=by
    unfold PhysicalFiniteHeightLayer.observedGeometry finiteClippedEnvelopeGeometry
    exact div_nonneg (mul_nonneg (rad _ _ _) (rad _ _ _)) (by positivity)
  have geo:=Finset.sum_nonneg (s:=Finset.univ) (fun i _=>mul_nonneg (div_nonneg (θ i) (by norm_num : (0:ℝ)≤2)) (geom i))
  have sl : -physicalKSHeightLinearTerm φ hφ t x≤C*V^2:=(neg_le_abs _).trans lc
  have lin:=mul_le_mul_of_nonneg_left sl tp
  have num : Θ*(E+C*V^2)≤2*(E+C)*V^(4/3:ℝ):=by
    have ex : V^(-2/3-α)≤V^(-2/3:ℝ):=Real.rpow_le_rpow_of_exponent_le V1 (by linarith only [ha])
    have sq : E≤E*V^2:=le_mul_of_one_le_right ep (one_le_pow₀ V1)
    have powid : V^(-2/3:ℝ)*V^2=V^(4/3:ℝ):=by rw [←Real.rpow_natCast _ 2,←Real.rpow_add vp];norm_num
    calc
      _≤(2*V^(-2/3:ℝ))*((E+C)*V^2):=mul_le_mul (sum.trans (by linarith only [ex])) (by linarith only [sq]) (by positivity) (by positivity)
      _=2*(E+C)*V^(4/3:ℝ):=by rw [←powid];ring
  have H:=physicalFiniteSignedWeakPressure_split j 0 0 (t,x) 1
  simp only [one_pow,mul_one,zero_mul,add_zero] at H
  change physicalFiniteSignedWeakPressure j 0 0 (t,x)=deriv (physicalKSHeightSlope φ hφ t) x/2-
    Θ*physicalKSHeightLinearTerm φ hφ t x/2+(∑ i,(j i).θ*(j i).observedFootError 0 0 (t,x))/2-
    (∑ i,(j i).θ/2*(j i).observedGeometry 0 0 t x)-Δ/4 at H
  linarith only [H,foot,geo,lin,num]
end KS.Stability

