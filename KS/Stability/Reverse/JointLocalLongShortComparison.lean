import KS.Stability.Reverse.JointLocalAgeAction
import KS.Stability.Reverse.JointLocalShortSupport
open Set Filter MeasureTheory
open scoped Topology
namespace KS.Stability

/-- True localized long/short value comparison from the linear sources
at same-site short-age supporting points. The coarse time modulus is
used for absolute continuity only and does not enter the final price. -/
theorem reverse_joint_local_long_short_comparison (H U e : ℝ→ℝ→ℝ)
    {a b h T X M K E : ℝ} (hp : 0<h) (tp : 0<T) (mp : 0≤M) (kp : 0≤K)
    (margin : X∈Ioo (a+(h+T)*M) (b-(h+T)*M))
    (lip : ∀ t∈Icc 0 T,∀ x∈Icc a b,∀ y∈Icc a b, |H t x-H t y|≤M*|x-y|)
    (clk : ∀ t∈Icc 0 T,∀ s∈Icc 0 T,∀ x∈Icc a b, |H t x-H s x|≤K*|t-s|)
    (dx : ∀ t∈Ioo 0 T,∀ x∈Ioo a b,HasDerivAt (H t) (U t x) x)
    (dt : ∀ t∈Ioo 0 T,∀ x∈Ioo a b,HasDerivAt (fun s => H s x) (e t x-(U t x)^2/2) t)
    (source : ∀ t∈Ioo 0 T,∀ f∈Ioo a b, |f-X|≤(h+T)*M → ∀ p : ℝ,
      (∀ z∈Icc a b, H t f+p*(z-f)-(z-f)^2/(2*h)≤H t z) → |e t f|≤E) :
    |finiteProtectedHLValue (H T) a b h X-
      finiteProtectedHLValue (H 0) a b (h+T) X|≤E*T := by
  let A := fun s => finiteProtectedHLValue (H s) a b (h+T-s) X
  have nR := mul_nonneg (add_pos hp tp).le mp
  have xm : X∈Icc a b := ⟨by linarith [margin.1],by linarith [margin.2]⟩
  have age (s : ℝ) (hs : s∈Icc 0 T) : 0<h+T-s := by linarith [hs.2]
  have cont (s : ℝ) (hs : s∈Icc 0 T) : ContinuousOn (H s) (Icc a b) :=
    (show LipschitzOnWith ⟨M,mp⟩ (H s) (Icc a b) from
      LipschitzOnWith.of_dist_le_mul fun x hx y hy => lip s hs x hx y hy).continuousOn
  have L : LipschitzOnWith ⟨K+M^2/2,by positivity⟩ A (Icc 0 T) :=
    LipschitzOnWith.of_dist_le_mul fun s hs t ht => by
      have height := finiteProtectedHLValue_height_nonexpansive (age s hs) mp xm
        (lip s hs) (lip t ht) (clk s hs t ht)
      have k := finiteProtectedHLValue_age_lipschitz (age t ht) (age s hs) mp xm (lip t ht)
      have tri := abs_sub_le (A s) (finiteProtectedHLValue (H t) a b (h+T-s) X) (A t)
      change |A s-A t|≤(K+M^2/2)*|s-t|
      rw [show (h+T-s)-(h+T-t)=t-s by ring,abs_sub_comm t s] at k
      dsimp only [A] at tri ⊢
      nlinarith only [height,k,tri]
  have AC : AbsolutelyContinuousOnInterval A 0 T := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval
    rw [uIcc_of_le tp.le]; exact L
  have rate : ∀ᵐ s : ℝ,s∈Icc 0 T → |deriv A s|≤E := by
    filter_upwards [AC.ae_differentiableAt,Measure.ae_ne volume (0:ℝ),Measure.ae_ne volume T] with s hd nc ne
    intro hs
    have si : s∈Ioo 0 T := ⟨lt_of_le_of_ne hs.1 (Ne.symm nc),lt_of_le_of_ne hs.2 ne⟩
    have ap := age s hs
    obtain ⟨f,hf,best,_,_⟩ := finiteProtectedHLValue_attained ap mp xm (lip s hs)
    have cap := reverse_joint_local_marker_speed_cap (H s) ap mp xm hf (lip s hs) best
    rw [abs_div,abs_of_pos ap,div_le_iff₀ ap] at cap
    have far : |f-X|≤(h+T)*M := by rw [abs_sub_comm]; nlinarith only [cap,mul_nonneg hs.1 mp]
    have fi : f∈Ioo a b := ⟨by linarith [margin.1,(abs_le.mp far).1],by linarith [margin.2,(abs_le.mp far).2]⟩
    have c : ∀ᶠ u in 𝓝 s,ContinuousOn (H u) (Icc a b) := by
      filter_upwards [Ioo_mem_nhds si.1 si.2] with u hu using cont u ⟨hu.1.le,hu.2.le⟩
    have atAge := reverse_joint_local_age_action H U e ap fi (dx s si f fi) (dt s si f fi) c best
      (hd (by rwa [uIcc_of_le tp.le]))
    change deriv A s=e s f at atAge
    rw [atAge]
    exact source s si f fi far _ (reverse_joint_local_short_support (H s) hp (by linarith only [hs.2]) best)
  have pay := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a:=0) (b:=T)
    (f:=deriv A) (C:=E) (rate.mono (fun s hs hm => hs ⟨(uIoc_of_le tp.le ▸ hm).1.le,(uIoc_of_le tp.le ▸ hm).2⟩))
  rw [AC.integral_deriv_eq_sub] at pay
  simpa only [A,add_sub_cancel_right,sub_zero,Real.norm_eq_abs,abs_of_pos tp,mul_comm E] using pay

end KS.Stability


