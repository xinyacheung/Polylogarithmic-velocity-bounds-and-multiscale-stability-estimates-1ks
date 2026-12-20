import KS.Stability.Reverse.JointLocalStrongAttractor
open Set Filter MeasureTheory
open scoped NNReal
namespace KS.Stability

/-- All labels inside an incoming common-base interval coalesce at the
actual strong track. The same compact rectangle and same strong pair
are used for both signs of separation. -/
theorem reverse_joint_local_strong_capture (H : ℝ→ℝ→ℝ) (Y : ℤ→ℝ→ℝ) (Z : ℝ→ℝ)
    {s t a b h A W o step α β : ℝ} (st : s≤t) (hp : 0<h) (Ap : 0<A) (small : W≤h*A/4)
    (Ky Kz : ℝ≥0) (zl : LipschitzOnWith Kz Z (Icc s t))
    (hc : ∀ τ∈Ioc s t,ContinuousOn (H τ) (Icc a b))
    (track : ∀ᵐ τ ∂(volume.restrict (Ioc s t)),
      ∃ l∈Icc a b,∃ r∈Icc a b,
      (∀ q∈Icc a b,shallowForesightAction (H τ) h (Z τ) l≤shallowForesightAction (H τ) h (Z τ) q) ∧
      (∀ q∈Icc a b,shallowForesightAction (H τ) h (Z τ) r≤shallowForesightAction (H τ) h (Z τ) q) ∧
      A≤((Z τ-l)/h-(Z τ-r)/h)/2 ∧ |deriv Z τ-((Z τ-l)/h+(Z τ-r)/h)/2|≤A/4)
    (cluster : ∀ i : ℤ,o+i*step∈Ioo α β → |Y i s-Z s|<W ∧ |Y i s-Z s|≤(A/2)*(t-s))
    (marks : ∀ i : ℤ,o+i*step∈Ioo α β → LipschitzOnWith Ky (Y i) (Icc s t) ∧
      ∀ᵐ τ ∂(volume.restrict (Ioc s t)),∃ f∈Icc a b,∃ g∈Icc a b,∃ θ∈Icc (0:ℝ) 1,
      (∀ q∈Icc a b,shallowForesightAction (H τ) h (Y i τ) f≤shallowForesightAction (H τ) h (Y i τ) q) ∧
      (∀ q∈Icc a b,shallowForesightAction (H τ) h (Y i τ) g≤shallowForesightAction (H τ) h (Y i τ) q) ∧
      deriv (Y i) τ=θ*((Y i τ-f)/h)+(1-θ)*((Y i τ-g)/h)) :
    ∀ i : ℤ,o+i*step∈Ioo α β → Y i t=Z t := by
  intro i hi
  obtain ⟨il,mk⟩ := marks i hi
  obtain ⟨ne,tm⟩ := cluster i hi
  apply reverse_joint_local_two_sided_capture (Y i) Z st Ap Ky Kz il zl ne tm
  filter_upwards [track,mk,ae_restrict_mem measurableSet_Ioc] with τ tr marker hm near
  obtain ⟨l,hl,r,hr,lm,rm,jump,mid⟩ := tr
  exact reverse_joint_local_strong_attractor (H τ) hp Ap (hc τ hm) hl hr lm rm marker jump mid (near.le.trans small)

end KS.Stability
