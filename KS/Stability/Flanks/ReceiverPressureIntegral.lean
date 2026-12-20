import KS.Stability.JointWalls.TrueFootCharge
import KS.Stability.JointWalls.PressureSplit
import KS.Stability.FiniteIntervals.HLUniformAncestorFootSource
import KS.Stability.PhysicalSpace.TwoFlankJointTimeFields
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

set_option maxHeartbeats 600000 in
theorem macro_flank_receiver_pressure_integral {κ d α : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤d) (budget : 4+κ<d*(κ/2000)) (ha : 0<α) :
    ∃ m : ℝ,1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (V₀ : ℝ) (n : ℕ),let A:=scaleAmplitude V₀ (κ/2000)
    1≤V₀ → m≤A n → ∀ (p : (i : Fin (n+1))→HLProtectedReceiver φ hφ (A i.val) d α)
    (t l w : ℝ),0<t → (∀ i,t∈Icc (p i).start (p i).finish) →
    (∀ i,t∈Icc (p i).layer.a (p i).layer.b) →
    (∀ i x,x∈Ioo l (l+w) → |x-(p i).center t|≤3*(p i).width) →
    ∀ (R : ℝ) (rp : 0<R) (K : ℝ),0<K → ∀ Y : ℝ→ℝ,MemLp Y 2 volume →
    (∀ x,x∉Ioo l (l+w) → Y x=0) →
    let q:=physicalTwoFlankWeight φ hφ R rp K (31/25) (5/4)
    let U:=physicalKSHeightSlope φ hφ t
    Integrable (fun x=>(physicalFiniteSignedWeakPressure (fun i=>(p i).layer) 0 0 (t,x)+
      (deriv (fun s=>q s x) t+U x*deriv (q t) x)/(2*q t x))*(Y x)^2) := by
  have hg : 0<κ/2000 ∧ κ/2000<1:=⟨by positivity,by linarith only [hk₁]⟩
  obtain ⟨m,hm,fee⟩:=joint_wall_true_foot_charge ha hg
  obtain ⟨E,ep,feet⟩:=finite_HL_uniform_ancestor_foot_source hk hk₁ D1 budget
  refine ⟨m,hm,?_⟩
  intro φ hφ V₀ n A h0 active p t l w ht times layer near R rp K kp Y NY off q U
  let j:=fun i=>(p i).layer
  have amp (i : Fin (n+1)) : 1≤A i.val:=Real.one_le_rpow h0 (pow_nonneg (by linarith only [hg.2]) _)
  have wt (i : Fin (n+1)) : (j i).θ=(A i.val)^(-(2/3+α)):=by rw [(p i).weight];congr 1;ring
  have FF:=fee V₀ n φ hφ j t l w E Y NY off h0 active ep wt (fun i=>(p i).amplitude.le) (by
    intro x hx i
    have H:=feet (p i) (amp i) t (times i) x (near i x hx)
    exact ⟨H _ (by simp [j]),H _ (by simp [j])⟩)
  have base:=(joint_wall_pressure_split_of_integrable j t l w ht layer Y NY off FF.1).1
  let M:=fun x=>(deriv (fun s=>q s x) t+U x*deriv (q t) x)/(2*q t x)
  have dt : Continuous (fun x=>deriv (fun s=>q s x) t):=by
    apply continuous_iff_continuousAt.mpr
    intro x
    have time:= (physicalTwoFlankWeight_joint_time_field φ hφ R rp kp (31/25) (5/4) ht (le_refl t) (show x-1≤x+1 by linarith)).2
    have C : ContinuousOn (fun y=>deriv (fun s=>q s y) t) (Icc (x-1) (x+1)):=time.comp (f:=fun y : ℝ=>(t,y))
      ((continuous_const.prodMk continuous_id).continuousOn) (fun y hy=>⟨⟨le_rfl,le_rfl⟩,hy⟩)
    exact C.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have Cq : ContDiff ℝ 1 (q t):=(physicalTwoFlankWeight_space_contDiff_four φ hφ R rp kp (31/25) (5/4) ht).of_le (by decide)
  have Cu : Continuous U:=(physicalKSHeightSlope_space_contDiff_four φ hφ ht).continuous
  have qpos (x : ℝ) : 0<q t x:=by
    have H:=physicalTwoFlankWeight_bounds φ hφ R rp K (by norm_num : (0:ℝ)≤31/25) (by norm_num : (31/25:ℝ)<5/4) (by norm_num) t x
    exact H.1.trans_le H.2.1
  have cm : Continuous M:=(dt.add (Cu.mul (contDiff_one_iff_deriv.mp Cq).2)).div (continuous_const.mul Cq.continuous)
    (fun x=>mul_ne_zero (by norm_num : (2:ℝ)≠0) (qpos x).ne')
  obtain ⟨b,bd⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Icc l (l+w)) cm.continuousOn
  have im:=(joint_wall_protected_moment NY cm.measurable off (fun x hx=>bd x (mem_Icc_of_Ioo hx))).1
  exact (base.add im).congr (.of_forall (fun x=>(add_mul _ _ _).symm))

end KS.Stability
