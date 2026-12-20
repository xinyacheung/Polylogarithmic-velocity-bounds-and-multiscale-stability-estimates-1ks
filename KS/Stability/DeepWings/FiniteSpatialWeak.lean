import KS.Stability.DeepWings.FiniteEnvelopeTransport
import Mathlib.Analysis.BoundedVariation
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology
namespace KS.Stability

/-- Weak spatial transfer on the real buffered finite envelope. The
flux vanishes at the two cutoff walls, including when a wall crosses
an actual chord. The slope derivative contributes exactly −Δ/h. -/
theorem finiteTwoFoot_wing_weak_spatial {H U : ℝ → ℝ} {u v h L K c d : ℝ}
    (uv : u≤v) (hp : 0<h) (Lp : 0≤L) (cd : c≤d)
    (room : Icc c d⊆Ioo (u+4*h*L) (v-4*h*L))
    (lip : ∀ x∈Icc u v,∀ y∈Icc u v,|H x-H y|≤L*|x-y|)
    (hU : ∀ x∈Ioo u v,HasDerivAt H (U x) x)
    (UL : ∀ x∈Ioo u v,∀ y∈Ioo u v,|U x-U y|≤K*|x-y|)
    (ζ : ℝ → ℝ) (Z : ContDiff ℝ 1 ζ) (zc : ζ c=0) (zd : ζ d=0) :
    let C := twoFootEnvelopeIn H h u v
    let Δ := fun x => H x-C x
    let p := deriv C
    (∫ x in c..d,deriv Δ x*(p x*ζ x)) =
      -(∫ x in c..d,Δ x*(p x*deriv ζ x-ζ x/h)) := by
  intro C Δ p
  let J := Ioo (u+4*h*L) (v-4*h*L)
  have length : 0≤4*h*L := by positivity
  have inside (x : ℝ) (hx : x∈J) : x∈Ioo u v :=
    ⟨by linarith only [hx.1,length],by linarith only [hx.2,length]⟩
  let κ : ℝ≥0 := ⟨max K h⁻¹,(inv_pos.mpr hp).le.trans (le_max_right ..)⟩
  have pl : LipschitzOnWith κ p J := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq,Real.dist_eq]
    change |p x-p y|≤max K h⁻¹*|x-y|
    exact (finiteTwoFoot_local_slope_lipschitz uv hp Lp lip hU UL).2 x hx y hy
  have uc : ContinuousOn U (Icc c d) := by
    have H : LipschitzOnWith ⟨max 0 K,le_max_left ..⟩ U (Icc c d) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      simp only [Real.dist_eq]
      exact (UL x (inside x (room hx)) y (inside y (room hy))).trans
        (mul_le_mul_of_nonneg_right (le_max_right 0 K) (abs_nonneg _))
    exact H.continuousOn
  have D (x : ℝ) (hx : x∈J) := finiteTwoFoot_wing_transport uv hp Lp lip hU UL x hx
  have pc := (pl.mono room).continuousOn
  have hcont : ContinuousOn (fun x => U x-p x) (Icc c d) := uc.sub pc
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let KΔ : ℝ≥0 := ⟨max 0 B,le_max_left ..⟩
  have dl : LipschitzOnWith KΔ Δ (Icc c d) := by
    apply (convex_Icc c d).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun x hx => (D x (room hx)).2.1.hasDerivWithinAt)
    intro x hx
    exact_mod_cast (hB x hx).trans (le_max_right 0 B)
  have dac := (show LipschitzOnWith KΔ Δ (uIcc c d) by rwa [uIcc_of_le cd]).absolutelyContinuousOnInterval
  have pac := (show LipschitzOnWith κ p (uIcc c d) by rw [uIcc_of_le cd]; exact pl.mono room).absolutelyContinuousOnInterval
  obtain ⟨Bζ, bBζ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((Z.continuous_deriv (by norm_num)).continuousOn (s:=Icc c d))
  let Kζ : ℝ≥0 := ⟨max 0 Bζ,le_max_left ..⟩
  have za : AbsolutelyContinuousOnInterval ζ c d := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K:=Kζ)
    rw [uIcc_of_le cd]
    apply (convex_Icc c d).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun x _ => ((Z.differentiable (by norm_num) x).hasDerivAt).hasDerivWithinAt)
    intro x hx
    exact_mod_cast (bBζ x hx).trans (le_max_right 0 Bζ)
  have prod := pac.mul za
  have ib := dac.integral_mul_deriv_eq_deriv_mul prod
  rw [show (p*ζ) d=0 by simp [zd],show (p*ζ) c=0 by simp [zc],mul_zero,mul_zero,sub_self,zero_sub] at ib
  have pa := pl.ae_differentiableWithinAt_of_mem_real
  have eq : ∀ᵐ x : ℝ,x∈uIoc c d →
      Δ x*deriv (p*ζ) x=Δ x*(p x*deriv ζ x-ζ x/h) := by
    filter_upwards [pa] with x hx hx'
    have hJ : x∈J := room (by simpa only [uIcc_of_le cd] using uIoc_subset_uIcc hx')
    have pd := (hx hJ).differentiableAt (Ioo_mem_nhds hJ.1 hJ.2)
    rw [(pd.hasDerivAt.mul ((Z.differentiable (by norm_num) x).hasDerivAt)).deriv]
    have form : deriv p x*Δ x=-(Δ x/h) := (D x hJ).2.2
    change Δ x*(deriv p x*ζ x+p x*deriv ζ x)=Δ x*(p x*deriv ζ x-ζ x/h)
    calc
      _ = (deriv p x*Δ x)*ζ x+Δ x*(p x*deriv ζ x) := by ring
      _ = _ := by rw [form]; ring
  have F : (∫ x in c..d,Δ x*deriv (p*ζ) x)=
      ∫ x in c..d,Δ x*(p x*deriv ζ x-ζ x/h) := intervalIntegral.integral_congr_ae eq
  change (∫ x in c..d,Δ x*deriv (p*ζ) x)=-(∫ x in c..d,deriv Δ x*(p x*ζ x)) at ib
  linarith only [ib,F]

end KS.Stability
