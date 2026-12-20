import KS.Stability.JointWalls.ProtectedMoment
import KS.Stability.Reverse.StoppedOpenFootIntegral
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- C1 supplies the linear term at each actual physical foot in its own
frame. No smaller-amplitude history at a remote ancestor foot is assumed. -/
theorem joint_wall_true_foot_charge {a g : ℝ} (ha : 0<a) (hg : 0<g ∧ g<1) :
    ∃ m : ℝ,1<m ∧ ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) (t l w E : ℝ) (Y : ℝ → ℝ),
      let V := scaleAmplitude V₀ g n
      let F := fun x => ∑ i,(j i).θ/2*(j i).observedFootError 0 0 (t,x)
      MemLp Y 2 volume → (∀ x,x∉Ioo l (l+w) → Y x=0) → 1≤V₀ → m≤V → 0≤E →
      (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+a))) →
      (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) →
      (∀ x∈Ioo l (l+w),∀ i,
        let z := x-(j i).speed*(t-(j i).epoch)
        |physicalKSHeightLinearTerm φ hφ t ((j i).finiteLeft t z+(j i).speed*(t-(j i).epoch))|≤E ∧
        |physicalKSHeightLinearTerm φ hφ t ((j i).finiteRight t z+(j i).speed*(t-(j i).epoch))|≤E) →
      Integrable (fun x => F x*(Y x)^2) ∧ (∫ x,F x*(Y x)^2)≤(E*V^(-2/3-a))*(∫ x,(Y x)^2) := by
  obtain ⟨m,hm,Small⟩ := stopped_deep_curvature_budget ha hg
  refine ⟨m,hm,?_⟩
  intro V₀ n φ hφ j t l w E Y V F NY out h0 mv hE θ cap feet
  have hp := scaleAmplitude_prefix_ge h0 hg mv
  have wt (i : Fin (n+1)) : 0≤(j i).θ := by
    rw [θ]; exact Real.rpow_nonneg ((zero_lt_one.trans hm).le.trans (hp i.val (Nat.le_of_lt_succ i.isLt))) _
  have pair (i : Fin (n+1)) (x : ℝ) : (j i).observedFootError 0 0 (t,x)=
      (j i).ownFootError (t,x-(j i).speed*(t-(j i).epoch)) := by
    simp [PhysicalFiniteHeightLayer.observedFootError]
  have fm (i : Fin (n+1)) : Measurable (fun x => (j i).observedFootError 0 0 (t,x)) := by
    simp_rw [pair]
    exact (reverse_actual_foot_measurable (j i)).comp
      (measurable_const.prodMk (measurable_id.sub measurable_const))
  apply joint_wall_protected_moment NY (Finset.measurable_sum (f:=fun i x => (j i).θ/2*(j i).observedFootError 0 0 (t,x))
    _ (fun i _ => measurable_const.mul (fm i))) out
  intro x hx
  have each (i : Fin (n+1)) : |(j i).observedFootError 0 0 (t,x)|≤E := by
    let z := x-(j i).speed*(t-(j i).epoch)
    let W := (j i).finiteWeight t z
    let P := physicalKSHeightLinearTerm φ hφ t ((j i).finiteLeft t z+(j i).speed*(t-(j i).epoch))
    let R := physicalKSHeightLinearTerm φ hφ t ((j i).finiteRight t z+(j i).speed*(t-(j i).epoch))
    have bounds := feet x hx i
    change |P|≤E ∧ |R|≤E at bounds
    have w0 : 0≤W := ((j i).finiteWeight_mem t z).1
    have w1 : 0≤1-W := sub_nonneg.mpr ((j i).finiteWeight_mem t z).2
    have coord : x+0*(t-0)-(j i).speed*(t-(j i).epoch)=z := by dsimp [z];ring
    change |(j i).finiteFootSource t (x+0*(t-0)-(j i).speed*(t-(j i).epoch))|≤E
    rw [coord]
    change |(1-W)*P+W*R|≤E
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg w0,abs_of_nonneg w1]
    linarith only [mul_le_mul_of_nonneg_left bounds.1 w1,mul_le_mul_of_nonneg_left bounds.2 w0]
  have z := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    show |(j i).θ/2*(j i).observedFootError 0 0 (t,x)|≤(j i).θ/2*E by
      rw [abs_mul,abs_of_nonneg (div_nonneg (wt i) (by norm_num))]
      exact mul_le_mul_of_nonneg_left (each i) (div_nonneg (wt i) (by norm_num))))
  rw [←Finset.sum_mul,←Finset.sum_div] at z
  have b := mul_le_mul_of_nonneg_right (Small V₀ n φ hφ j h0 mv θ cap).1 hE
  change |∑ i,(j i).θ/2*(j i).observedFootError 0 0 (t,x)|≤_
  linarith only [z,b]
end KS.Stability