import KS.Stability.Estimates.TerminalParentStrictContact
import KS.Stability.Localization.ContactInnerVolume
import Mathlib.Analysis.Calculus.Deriv.Prod
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace KS.Stability

/-- The two limiting distributions tested with one localized Gibbs
weight, in the frame of the chosen contact slope. -/
def TerminalGibbsBalances (a b l h : ℝ) (F : ℝ × ℝ → ℝ)
    (w : ℝ → ℝ → ℝ) : Prop :=
  let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))
  ∀ (p : ℝ) (ψ χ : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ →
    ContDiff ℝ (⊤ : ℕ∞) χ → tsupport χ ⊆ Ioo a b ×ˢ Ioo l h →
    (∀ z,0≤χ z) → ∀ τ > 0,
    let gap := fun z => ψ z-F z
    let W := fun z => χ z*Real.exp (gap z/τ)
    let v := fun z : ℝ × ℝ => w z.1 z.2-p
    let B := fun z => fderiv ℝ ψ z (1,p)-p^2/2
    let q := fun z => fderiv ℝ ψ z (0,1)-p
    let d := fun z => fderiv ℝ χ z (1,p)
    let e := fun z => (v z)^2/2*d z+(v z)^3/3*fderiv ℝ χ z (0,1)
    let H := fun z => W z*(B z+(v z)^2/2)
    let E := fun z => W z*(((v z)^2/2)*(B z+(v z)^2/2)+((v z)^3/3)*(q z-v z))
    let D := fun z => Real.exp (gap z/τ)*d z
    let J := fun z => Real.exp (gap z/τ)*e z
    Integrable W μ ∧ Integrable (fun z => W z*(v z)^2) μ ∧ Integrable H μ ∧ Integrable E μ ∧
      Integrable D μ ∧ Integrable J μ ∧
      (∫ z,H z ∂μ)+τ*(∫ z,D z ∂μ)=0 ∧ 0≤(∫ z,E z ∂μ)+τ*(∫ z,J z ∂μ)

/-- A physical lower contact on a compactly contained rectangle has
nonnegative Hamiltonian defect under the two true Gibbs balances. -/
theorem actual_terminal_no_negative_contact (a b l h : ℝ) (F : ℝ × ℝ → ℝ)
    (w : ℝ → ℝ → ℝ)
    (moment : MemLp (Function.uncurry w) 4
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))))
    (balances : TerminalGibbsBalances a b l h F w)
    (z₀ : ℝ × ℝ) (hz : z₀∈Ioo a b ×ˢ Ioo l h) (ψ : ℝ × ℝ → ℝ)
    (Fc : ContinuousAt F z₀) (ψc : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (touch : ψ z₀=F z₀) (low : ∀ᶠ z in 𝓝 z₀,ψ z≤F z)
    (V P : ℝ) (dt : HasDerivAt (fun t => ψ (t,z₀.2)) V z₀.1)
    (dx : HasDerivAt (fun x => ψ (z₀.1,x)) P z₀.2) : 0≤V+P^2/2 := by
  by_contra! neg
  let ψ' := fun z : ℝ × ℝ => ψ z-((z.1-z₀.1)^2+(z.2-z₀.2)^2)
  have smooth : ContDiff ℝ (⊤ : ℕ∞) ψ' := ψc.sub (by fun_prop)
  let B := fun z => fderiv ℝ ψ' z (1,P)-P^2/2
  let q := fun z => fderiv ℝ ψ' z (0,1)-P
  let δ := -(V+P^2/2)/2
  have δp : 0<δ := by dsimp [δ]; linarith
  obtain ⟨R,Rp,Rlow⟩ := Metric.mem_nhds_iff.mp low
  obtain ⟨_,dt',dx',_⟩ := actual_terminal_strict_contact z₀ (R/2) 1 V P one_pos F ψ touch
    (fun z hz => Rlow (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (by linarith)))) dt dx
  have ft : fderiv ℝ ψ' z₀ (1,0) = V := by
    have H := ((smooth.differentiable (by simp) z₀).hasFDerivAt).comp_hasDerivAt z₀.1
      ((hasDerivAt_id z₀.1).prodMk (hasDerivAt_const z₀.1 z₀.2))
    change HasDerivAt (fun t => ψ' (t,z₀.2)) (fderiv ℝ ψ' z₀ (1,0)) z₀.1 at H
    exact H.unique (by simpa only [ψ',one_mul] using dt')
  have fx : fderiv ℝ ψ' z₀ (0,1) = P := by
    have H := ((smooth.differentiable (by simp) z₀).hasFDerivAt).comp_hasDerivAt z₀.2
      ((hasDerivAt_const z₀.2 z₀.1).prodMk (hasDerivAt_id z₀.2))
    change HasDerivAt (fun x => ψ' (z₀.1,x)) (fderiv ℝ ψ' z₀ (0,1)) z₀.2 at H
    exact H.unique (by simpa only [ψ',one_mul] using dx')
  have B0 : B z₀=V+P^2/2 := by
    have H : (1,P)=(1,0)+P • ((0,1):ℝ × ℝ) := by ext <;> simp
    dsimp only [B]
    rw [H,map_add,map_smul,ft,fx,smul_eq_mul]
    ring
  have q0 : q z₀=0 := by dsimp [q]; rw [fx,sub_self]
  have contB : Continuous B := ((smooth.continuous_fderiv (by simp)).clm_apply continuous_const).sub continuous_const
  have contq : Continuous q := ((smooth.continuous_fderiv (by simp)).clm_apply continuous_const).sub continuous_const
  have EB : ∀ᶠ z in 𝓝 z₀,B z < -δ := contB.continuousAt.eventually_lt_const (by rw [B0]; dsimp [δ]; linarith)
  have Eq : ∀ᶠ z in 𝓝 z₀,(q z)^2 < 3*δ/4 :=
    (contq.pow 2).continuousAt.eventually_lt_const (by change q z₀ ^ 2 < _; simpa only [q0,zero_pow (by decide : (2:ℕ)≠0)] using (show 0<3*δ/4 by positivity))
  have EZ := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz
  obtain ⟨r,rp,inside⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem EZ (Filter.inter_mem low (Filter.inter_mem EB Eq)))
  have incl : closedBall z₀ (r/2) ⊆ Metric.ball z₀ r :=
    fun z hz => Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (by linarith))
  obtain ⟨eq,_,_,χ,ρ,A,ρp,An,χc,χs,χp,core,ring⟩ :=
    actual_terminal_strict_contact_gibbs_cutoff z₀ (r/2) 1 V P (by positivity) one_pos F ψ
      Fc ψc.continuous.continuousAt touch (fun z hz => (inside (incl hz)).2.1) dt dx
  let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))
  let gap := fun z => ψ' z-F z
  have Cgap : ContinuousAt gap z₀ := smooth.continuous.continuousAt.sub Fc
  obtain ⟨S,Sm,Sp,Score⟩ := local_contact_inner_volume a b l h z₀ gap ρ (-A)
    ρp (neg_pos.mpr An) hz Cgap (by dsimp only [gap]; simpa only [ψ',one_mul] using sub_eq_zero.mpr eq)
  have supp : tsupport χ ⊆ Ioo a b ×ˢ Ioo l h := fun z hz' => (inside (incl (χs hz'))).1
  let v := fun z : ℝ × ℝ => w z.1 z.2-P
  let d := fun z => fderiv ℝ χ z (1,P)
  let s := fun z : ℝ × ℝ => fderiv ℝ χ z (0,1)
  let e := fun z => (v z)^2/2*d z+(v z)^3/3*s z
  have dc : Continuous d := (χc.continuous_fderiv (by simp)).clm_apply continuous_const
  have sc : Continuous s := (χc.continuous_fderiv (by simp)).clm_apply continuous_const
  let box := Icc a b ×ˢ Icc l h
  have bx : IsCompact box := isCompact_Icc.prod isCompact_Icc
  obtain ⟨D,Dcap⟩ := bx.exists_bound_of_continuousOn dc.continuousOn
  obtain ⟨L,Lcap⟩ := bx.exists_bound_of_continuousOn sc.continuousOn
  let K := max 1 (max D L)
  let cap := fun z => K*(1+(v z)^4)
  have Kp : 0≤K := zero_le_one.trans (le_max_left ..)
  have lp : MemLp v 4 μ := moment.sub (memLp_const P)
  have vi : Integrable (fun z => (v z)^4) μ := by
    simpa only [Real.norm_eq_abs,show (4:ℕ)=2*2 by decide,pow_mul,sq_abs] using lp.integrable_norm_pow' (p:=4)
  have ci : Integrable cap μ := ((integrable_const 1).add vi).const_mul K
  have boxae : ∀ᵐ z ∂μ,z∈box := by
    dsimp only [μ]
    rw [Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono
      (fun z hz => ⟨mem_Icc_of_Ioc hz.1,mem_Icc_of_Ioc hz.2⟩)
  have DB (z : ℝ × ℝ) (hz : z∈box) : |d z|≤K :=
    (by simpa only [Real.norm_eq_abs] using Dcap z hz : |d z|≤D).trans
      ((le_max_left D L).trans (le_max_right 1 _))
  have SB (z : ℝ × ℝ) (hz : z∈box) : |s z|≤K :=
    (by simpa only [Real.norm_eq_abs] using Lcap z hz : |s z|≤L).trans
      ((le_max_right D L).trans (le_max_right 1 _))
  have ed : ∀ᵐ z ∂μ,|d z|≤cap z := boxae.mono fun z hz =>
    (DB z hz).trans (by dsimp only [cap]; nlinarith only [mul_nonneg Kp (show 0≤(v z)^4 by positivity)])
  have ee : ∀ᵐ z ∂μ,|e z|≤cap z := by
    filter_upwards [boxae] with z hz
    let u := |v z|
    have up : 0≤u := abs_nonneg _
    have u4 : u^4=(v z)^4 := by dsimp [u]; rw [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs,←pow_mul]
    have U : u^2/2+u^3/3≤1+u^4 := by
      by_cases h : u≤1
      · nlinarith only [pow_le_one₀ up h (n:=2),pow_le_one₀ up h (n:=3),pow_nonneg up 4]
      · have h' : 1≤u := le_of_not_ge h
        nlinarith only [pow_le_pow_right₀ h' (show 2≤4 by decide),
          pow_le_pow_right₀ h' (show 3≤4 by decide),pow_nonneg up 4]
    calc
      |e z| ≤ (v z)^2/2*|d z|+u^3/3*|s z| := by
        dsimp only [e]
        refine (abs_add_le ..).trans_eq ?_
        rw [abs_mul,abs_mul,abs_div,abs_div,abs_pow,abs_pow,sq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
          abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
      _ ≤ K*(u^2/2+u^3/3) := by
        have A := mul_le_mul_of_nonneg_left (DB z hz) (show 0≤(v z)^2/2 by positivity)
        have C := mul_le_mul_of_nonneg_left (SB z hz) (show 0≤u^3/3 by positivity)
        dsimp only [u]
        rw [sq_abs]
        linarith only [A,C]
      _ ≤ cap z := by dsimp only [cap]; rw [←u4]; exact mul_le_mul_of_nonneg_left U Kp
  refine (local_contact_from_gibbs_balances μ S Sm χ gap B q v d e cap A δ δp Sp
    (Eventually.of_forall χp) ?_ ?_ ?_ ed ee ci) ?_
  · intro z hz
    obtain ⟨dist,hg⟩ := Score z hz
    exact ⟨(core z dist).1.ge,by simpa only [neg_neg] using hg⟩
  · exact Eventually.of_forall fun z hn => by
      have H := inside (incl (χs (subset_tsupport _ hn)))
      exact ⟨H.2.2.1.le,H.2.2.2.le⟩
  · exact Eventually.of_forall fun z hn => (by simpa only [gap,ψ',one_mul] using ring z (fun zero => by
      have D0 : d z=0 := by simp [d,zero]
      have S0 : s z=0 := by simp [s,zero]
      exact hn.elim (fun h => h D0) (fun h => h (by simp [e,D0,S0]))))
  · exact balances P ψ' χ smooth χc supp χp

end KS.Stability
