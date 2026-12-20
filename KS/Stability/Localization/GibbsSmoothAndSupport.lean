import KS.Stability.Localization.GibbsSpaceJet
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Fixed coordinate derivatives of a globally smooth extension. -/
theorem local_gibbs_coordinate_slots (f : ℝ×ℝ→ℝ) (cf : ContDiff ℝ (⊤ : ℕ∞) f) :
    let X := fun z => fderiv ℝ f z (0,1)
    let T := fun z => fderiv ℝ f z (1,0)
    ContDiff ℝ (⊤ : ℕ∞) X ∧ ContDiff ℝ (⊤ : ℕ∞) T ∧
    (∀ t x,HasDerivAt (fun y => f (t,y)) (X (t,x)) x) ∧
    (∀ t x,HasDerivAt (fun s => f (s,x)) (T (t,x)) t) := by
  intro X T
  have C : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := cf.fderiv_right (by simp)
  refine ⟨C.clm_apply contDiff_const,C.clm_apply contDiff_const,?_,?_⟩
  · intro t x
    have H : HasDerivAt (fun y : ℝ => (t,y)) (0,1) x := (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
    exact (cf.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt x H
  · intro t x
    have H : HasDerivAt (fun s : ℝ => (s,x)) (1,0) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact (cf.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t H
theorem local_gibbs_jet_from_smooth (I J : Set ℝ) (n : ℕ) (f : ℝ×ℝ→ℝ) (cf : ContDiff ℝ (⊤ : ℕ∞) f) :
    GibbsSpaceJet I J n (fun t x => f (t,x)) := by
  induction n generalizing f with
  | zero => exact cf.continuous.continuousOn
  | succ n ih =>
    obtain ⟨cx,_,dx,_⟩ := local_gibbs_coordinate_slots f cf
    exact ⟨cf.continuous.continuousOn,fun t x => fderiv ℝ f (t,x) (0,1),fun t _ x => dx t x,ih _ cx⟩
/-- Every spatial jet of a cutoff product vanishes at points outside
the closed spacetime support, even for an arbitrary multiplier. -/
theorem local_gibbs_support_faces {χ : ℝ×ℝ→ℝ} (A : ℝ→ℝ→ℝ) {t x : ℝ} (out : (t,x)∉tsupport χ) :
    let K := fun t x => χ (t,x)*A t x
    (∀ i : ℕ,iteratedDeriv i (K t) x=0) ∧
    HasDerivAt (fun s => K s x) 0 t ∧ fderiv ℝ χ (t,x)=0 ∧ χ (t,x)=0 := by
  intro K
  have nb : χ=ᶠ[𝓝 (t,x)] 0 := notMem_tsupport_iff_eventuallyEq.mp out
  have xn : Tendsto (fun y : ℝ => (t,y)) (𝓝 x) (𝓝 (t,x)) := (continuous_const.prodMk continuous_id).continuousAt
  have tn : Tendsto (fun s : ℝ => (s,x)) (𝓝 t) (𝓝 (t,x)) := (continuous_id.prodMk continuous_const).continuousAt
  have kx : K t=ᶠ[𝓝 x] (0:ℝ→ℝ) := by
    filter_upwards [xn.eventually nb] with y hy
    change χ (t,y)*A t y=0
    rw [show χ (t,y)=0 from hy,zero_mul]
  have kt : (fun s => K s x)=ᶠ[𝓝 t] (0:ℝ→ℝ) := by
    filter_upwards [tn.eventually nb] with s hs
    change χ (s,x)*A s x=0
    rw [show χ (s,x)=0 from hs,zero_mul]
  refine ⟨fun i => ?_,(hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq kt,?_,nb.eq_of_nhds⟩
  · rw [kx.iteratedDeriv_eq i]
    have zeroJet (j : ℕ) : iteratedDeriv j (0:ℝ→ℝ)=0 := by
      induction j with
      | zero => simp
      | succ j ih => rw [iteratedDeriv_succ,ih]; simp
    rw [zeroJet]; rfl
  · rw [nb.fderiv_eq]; simp
end KS.Stability
