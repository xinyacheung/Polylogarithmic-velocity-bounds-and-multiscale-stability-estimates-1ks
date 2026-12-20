import KS.Stability.FiniteIntervals.ProtectedHLMinimum
import KS.Stability.FiniteIntervals.GalileanDeepPast
import Mathlib.Analysis.Calculus.LocalExtr.Basic
open Set Filter MeasureTheory SchwartzMap
open scoped Topology
namespace KS.Stability

/-- Two distinct true minimizing feet give the physical speed of the
same forward observer whenever its action and position are
differentiable. The feet are frozen only in the comparison. -/
theorem actual_deep_wing_galilean_foresight_speed (φ : H1)
    (realφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch : ℝ)
    {t h a b M l r z' f' : ℝ} (tp : 0<t) (hp : 0<h) (Mp : 0≤M)
    (z : ℝ → ℝ) (hz : HasDerivAt z z' t)
    (inside : z t∈Ioo (a+2*h*M) (b-2*h*M))
    (cap : ∀ x∈Ioo a b,|physicalKSGalileanVelocity φ realφ p epoch t x|≤M)
    (lip : ∀ x∈Icc a b,∀ y∈Icc a b,
      |physicalKSGalileanHeight φ realφ p epoch t x-physicalKSGalileanHeight φ realφ p epoch t y|≤M*|x-y|)
    (hL : l∈Icc a b) (hR : r∈Icc a b) (lr : l<r) :
    let H := physicalKSGalileanHeight φ realφ p epoch
    let U := physicalKSGalileanVelocity φ realφ p epoch
    let e := fun τ x => physicalKSHeightLinearTerm φ realφ τ (x+p*(τ-epoch))
    let F := fun s => finiteProtectedHLValue (H s) a b h (z s)
    (∀ y∈Icc a b,shallowForesightAction (H t) h (z t) l≤shallowForesightAction (H t) h (z t) y) →
    (∀ y∈Icc a b,shallowForesightAction (H t) h (z t) r≤shallowForesightAction (H t) h (z t) y) →
    HasDerivAt F f' t →
    0<U t l-U t r ∧
    z'=(U t l+U t r)/2+(e t r-e t l)/(U t l-U t r) := by
  intro H U e F hl hr dF
  have Hx (y : ℝ) (_ : y∈Ioo a b) := hasDerivAt_physicalKSGalileanHeight_space φ realφ p epoch t y tp
  obtain ⟨_,ul,_⟩ := finiteProtectedHL_minimizer_lock hp Mp inside lip Hx cap hL hl
  obtain ⟨_,ur,_⟩ := finiteProtectedHL_minimizer_lock hp Mp inside lip Hx cap hR hr
  have derive (x : ℝ) (hx : x∈Icc a b) (vx : U t x=(z t-x)/h)
      (minimum : ∀ y∈Icc a b,shallowForesightAction (H t) h (z t) x≤
        shallowForesightAction (H t) h (z t) y) :
      f'=e t x-(U t x)^2/2+U t x*z' := by
    let C := fun s => shallowForesightAction (H s) h (z s) x
    have Ht := hasDerivAt_physicalKSGalileanHeight_time φ realφ p epoch tp x
    have q := (((hz.sub_const x).fun_pow 2).div_const (2*h))
    have cD : HasDerivAt C (e t x-(U t x)^2/2+U t x*z') t := by
      convert Ht.fun_add q using 1
      · funext i
        dsimp only [C,shallowForesightAction,H]
      · change e t x-(U t x)^2/2+U t x*z'=e t x-(U t x)^2/2+_
        rw [vx]
        norm_num
        field_simp [hp.ne']
    have loc : IsLocalMin (fun s => C s-F s) t := by
      have touch : F t=C t := finiteProtectedHLValue_eq_of_min hx minimum
      filter_upwards [Ioi_mem_nhds tp] with s hsp
      rw [touch,sub_self]
      apply sub_nonneg.mpr
      have cts : Continuous (shallowForesightAction (H s) h (z s)) := by
        have hcs : Continuous (H s) := by
          exact continuous_iff_continuousAt.mpr (fun x =>
            (hasDerivAt_physicalKSGalileanHeight_space φ realφ p epoch s x hsp).continuousAt)
        exact hcs.add (((continuous_const.sub continuous_id).pow 2).div_const _)
      have bd : BddBelow ((shallowForesightAction (H s) h (z s)) '' Icc a b) := by
        exact (isCompact_Icc.image cts).bddBelow
      exact csInf_le bd ⟨x,hx,rfl⟩
    have B := loc.hasDerivAt_eq_zero (cD.fun_sub dF)
    linarith only [B]
  have dl := derive l hL ul hl
  have dr := derive r hR ur hr
  change U t l=(z t-l)/h at ul
  change U t r=(z t-r)/h at ur
  have diff : U t l-U t r=(r-l)/h := by rw [ul,ur]; ring
  have pos : 0<U t l-U t r := diff.symm ▸ div_pos (sub_pos.mpr lr) hp
  refine ⟨pos,?_⟩
  have E : z'-(U t l+U t r)/2=(e t r-e t l)/(U t l-U t r) := by
    apply (eq_div_iff pos.ne').mpr
    nlinarith only [dl,dr]
  linarith only [E]

end KS.Stability
