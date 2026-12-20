import KS.Stability.Reverse.JointOddAffineCoefficient
open Set Filter MeasureTheory
open scoped Topology
namespace KS.Stability

/-- On the true right half of the odd KS front, both far-field conditions and
the centre conditions force an overshoot. This gives a necessary shape test
when matching actual cells against the proposed travelling profile. -/
theorem reverse_joint_true_shock_overshoot
    {ε : ℝ} (e0 : 0≤ε) (Φ : ℝ → ℝ) (cf : ContDiff ℝ 3 Φ)
    (centre : Φ 0=0) (flat : iteratedDeriv 2 Φ 0=0)
    (right : Tendsto Φ atTop (𝓝 (-1)))
    (dright : Tendsto (iteratedDeriv 2 Φ) atTop (𝓝 0))
    (ode : ∀ x∈Ici (0:ℝ),iteratedDeriv 3 Φ x+ε*deriv Φ x=(1-Φ x^2)/2)
    (mom : IntegrableOn (fun x => 1-Φ x^2) (Ioi (0:ℝ))) :
    (∫ x in Ioi (0:ℝ),1-Φ x^2) = -2*ε ∧ ∃ x∈Ioi (0:ℝ),1 < |Φ x| := by
  let G := fun x => 2*(iteratedDeriv 2 Φ x+ε*Φ x)
  have diff (x : ℝ) (hx : x∈Ici (0:ℝ)) : HasDerivAt G (1-Φ x^2) x := by
    have d := (cf.differentiable_iteratedDeriv (m:=2) (by decide) x).hasDerivAt
    have p := (cf.differentiable (by decide) x).hasDerivAt
    convert (d.add (p.const_mul ε)).const_mul 2 using 1
    have eq := ode x hx
    rw [iteratedDeriv_succ] at eq
    linarith
  have far : Tendsto G atTop (𝓝 (-2*ε)) := by
    convert ((dright.add (right.const_mul ε)).const_mul 2) using 2; ring
  have I := integral_Ioi_of_hasDerivAt_of_tendsto' diff mom far
  change (∫ x in Ioi (0:ℝ),1-Φ x^2)=-2*ε-G 0 at I
  simp [G,flat,centre] at I
  refine ⟨by linarith only [I],?_⟩
  by_contra! bounded
  have g : Continuous (fun x => 1-Φ x^2) := continuous_const.sub (cf.continuous.pow 2)
  have pp : ∀ x∈Ici (0:ℝ),0≤1-Φ x^2 := by
    intro x hx
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with h|h
    · simp [←h,centre]
    · have a := abs_le.mp (bounded x h)
      nlinarith only [mul_nonneg (sub_nonneg.mpr a.2) (show 0≤1+Φ x by linarith only [a.1])]
  have hf : ∀ᶠ x in 𝓝 (0:ℝ), (1/2:ℝ)<1-Φ x^2 :=
    Filter.Tendsto.eventually_const_lt (show (1/2:ℝ)<1-Φ 0^2 by rw [centre]; norm_num) (g.continuousAt (x:=0))
  obtain ⟨s,hs, inside⟩ := Metric.eventually_nhds_iff.mp hf
  let t := s/2
  have ht : 0<t := half_pos hs
  have lower : (∫ x in Ioc (0:ℝ) t,(1/2:ℝ))≤∫ x in Ioc (0:ℝ) t,1-Φ x^2 := by
    apply setIntegral_mono_on (integrableOn_const (by simp)) (mom.mono_set (fun _ hx => hx.1)) measurableSet_Ioc
    intro x hx
    apply (inside ?_).le
    rw [Real.dist_eq,sub_zero,abs_of_pos hx.1]
    exact lt_of_le_of_lt hx.2 (by dsimp [t]; linarith)
  have enlarge : (∫ x in Ioc (0:ℝ) t,1-Φ x^2)≤∫ x in Ioi (0:ℝ),1-Φ x^2 := by
    apply setIntegral_mono_set mom
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using pp x (mem_Ici.mpr (mem_Ioi.mp hx).le)
    · exact Filter.Eventually.of_forall (fun x hx => hx.1)
  simp [ht.le] at lower
  nlinarith only [lower,enlarge,I,ht,e0]

end KS.Stability


