import KS.Stability.FiniteIntervals.HLActualCapCut
import KS.Stability.DeepWings.ActualAsymmetricWingCutoff
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

noncomputable def macroFlankShapeCutoff (rad z x : ℝ) : ℝ :=
  hLUnitBump (rad⁻¹*(x-z))

/-- The main relative-energy cutoff and both asymmetric variance
tests occupy the same absolute spatial frame. The entire derivative
shell of both the cutoff and its square lies in a genuine flat wing. -/
theorem macro_flank_shape_cutoff :
    ∃ B : ℕ→ℝ,(∀ n,0≤B n) ∧ ∀ {rad h V : ℝ},0<rad → 0<h → 0<V → 40*h*V≤rad →
    ∀ z : ℝ,let ψ:=macroFlankShapeCutoff rad z
    let ζL:=fun x=>deepWingAsymmetricCutoff (8*h*V) (3*rad/5) (z-x)
    let ζR:=fun x=>deepWingAsymmetricCutoff (8*h*V) (3*rad/5) (x-z)
    ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ (∀ x,ψ x∈Icc (0:ℝ) 1) ∧
    (∀ x,|x-z|≤rad → ψ x=1) ∧ (∀ x,2*rad≤|x-z| → ψ x=0) ∧
    (∀ n x,|iteratedDeriv n ψ x|≤B n*(rad⁻¹)^n) ∧
    (∀ x,ψ x≠0 → 16*h*V< |x-z| → (x≤z → 1≤ζL x) ∧ (z<x → 1≤ζR x)) ∧
    (∀ x : ℝ,∀ n : ℕ,0<n → iteratedDeriv n ψ x≠0 ∨ deriv (fun y=>(ψ y)^2) x≠0 →
       (x≤z ∧ ζL x=1) ∨ (z<x ∧ ζR x=1)) := by
  let β:=hLUnitBump
  have bound (n : ℕ) : ∃ K : ℝ,0≤K ∧ ∀ x,|iteratedDeriv n (β : ℝ→ℝ) x|≤K:=by
    have hc:=(β.contDiff : ContDiff ℝ n (β : ℝ→ℝ)).continuous_iteratedDeriv n le_rfl
    obtain ⟨K,b⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (-2:ℝ) 2) hc.continuousOn
    refine ⟨max K 0,le_max_right ..,?_⟩
    intro x
    by_cases small : |x|≤2
    · exact (b x (abs_le.mp small)).trans (le_max_left ..)
    have loc : (β : ℝ→ℝ)=ᶠ[𝓝 x] (fun _=>0):=by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (lt_of_not_ge small)] with y hy
      exact β.zero_of_le_dist (by change 2≤dist y 0;simpa only [Real.dist_eq,sub_zero] using hy.le)
    rw [loc.iteratedDeriv_eq n,iteratedDeriv_fun_const_zero,abs_zero];exact le_max_right ..
  choose B bp bb using bound
  refine ⟨B,bp,?_⟩
  intro rad h V rp hp vp large z ψ ζL ζR
  have sc : ContDiff ℝ (⊤ : ℕ∞) ψ:=β.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have norm (x : ℝ) : |rad⁻¹*(x-z)|=|x-z|/rad:=by rw [abs_mul,abs_of_pos (inv_pos.mpr rp),div_eq_mul_inv,mul_comm]
  have flat (x : ℝ) (hx : |x-z|≤rad) : ψ x=1:=β.one_of_mem_closedBall (by
    change dist (rad⁻¹*(x-z)) 0≤1;rw [Real.dist_eq,sub_zero,norm];exact (div_le_one rp).mpr hx)
  have off (x : ℝ) (hx : 2*rad≤|x-z|) : ψ x=0:=β.zero_of_le_dist (by
    change 2≤dist (rad⁻¹*(x-z)) 0;rw [Real.dist_eq,sub_zero,norm];exact (le_div_iff₀ rp).mpr hx)
  have ck : HasCompactSupport ψ:=HasCompactSupport.intro (K:=Icc (z-2*rad) (z+2*rad)) isCompact_Icc (by
    intro x hx;apply off;by_contra! less;apply hx;obtain ⟨lo,hi⟩:=abs_lt.mp less;constructor <;> linarith)
  have prices (n : ℕ) (x : ℝ) : |iteratedDeriv n ψ x|≤B n*(rad⁻¹)^n:=by
    let f:=fun y=>β (rad⁻¹*y)
    change |iteratedDeriv n (fun y=>f (y-z)) x|≤_
    rw [iteratedDeriv_comp_sub_const]
    change |iteratedDeriv n (fun y=>β (rad⁻¹*y)) (x-z)|≤_
    rw [congrFun (iteratedDeriv_comp_const_mul (β.contDiff : ContDiff ℝ n (β : ℝ→ℝ)) rad⁻¹) (x-z),abs_mul,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr rp.le) n)]
    exact (mul_le_mul_of_nonneg_left (bb n _) (pow_nonneg (inv_nonneg.mpr rp.le) n)).trans_eq (mul_comm ..)
  have wing:= (deepWingAsymmetricCutoff_fields (ρ:=8*h*V) (W:=3*rad/5) (by positivity) (by positivity) (by linarith only [large,mul_pos hp vp])).2.2.1
  have wingAt (x : ℝ) (lo : 16*h*V≤|x-z|) (hi : |x-z|≤2*rad) :
      (x≤z → ζL x=1) ∧ (z≤x → ζR x=1):=by
    constructor
    · intro left
      apply wing
      rw [abs_of_nonpos (sub_nonpos.mpr left)] at lo hi
      constructor <;> linarith only [lo,hi,rp]
    · intro right
      apply wing
      rw [abs_of_nonneg (sub_nonneg.mpr right)] at lo hi
      constructor <;> linarith only [lo,hi,rp]
  refine ⟨sc,ck,fun _=>⟨β.nonneg,β.le_one⟩,flat,off,prices,?_,?_⟩
  · intro x nonzero lo
    have wi:=wingAt x lo.le (le_of_not_gt (fun H=>nonzero (off x H.le)))
    exact ⟨fun h=>(wi.1 h).ge,fun h=>(wi.2 h.le).ge⟩
  intro x n np nonzero
  have forbid (v : ℝ) (loc : ψ=ᶠ[𝓝 x] (fun _=>v)) : False:=by
    rcases nonzero with jet|sq
    · exact jet (by rw [loc.iteratedDeriv_eq n,iteratedDeriv_const,ite_eq_right np.ne'])
    · have eq : (fun y=>(ψ y)^2)=ᶠ[𝓝 x] (fun _=>v^2):=by
        filter_upwards [loc] with y hy;exact congrArg (fun w : ℝ=>w^2) hy
      exact sq (eq.deriv_eq.trans (deriv_const _ _))
  have lo : rad≤|x-z|:=by
    by_contra! less;apply forbid 1
    filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).mem_nhds less] with y hy
    exact flat y hy.le
  have hi : |x-z|≤2*rad:=by
    by_contra! more;apply forbid 0
    filter_upwards [(isOpen_lt continuous_const (continuous_id.sub continuous_const).abs).mem_nhds more] with y hy
    exact off y hy.le
  have wi:=wingAt x (by nlinarith only [lo,large,mul_pos hp vp]) hi
  rcases le_or_gt x z with left|right
  · exact Or.inl ⟨left,wi.1 left⟩
  · exact Or.inr ⟨right,wi.2 right.le⟩
end KS.Stability
