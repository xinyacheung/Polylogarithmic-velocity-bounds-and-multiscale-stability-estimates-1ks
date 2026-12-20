import KS.Stability.DeepWings.ActualTemplateAmplitudeLip
import KS.Stability.PhysicalSpace.SlopePDE
import KS.Stability.PhysicalSpace.ActualNormalizedCutoffFourier

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- All frozen-phase physical objectives have a common time Lipschitz
constant on the true compact time-space rectangle. It is a regularity
constant used for differentiation, with no role in the shape price. -/
theorem actual_deep_wing_real_objective_lipschitz (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {a b l r K M B C : ℝ} (ap : 0<a)
    (_ab : a≤b) (lr : l≤r) (Kp : 0≤K) (Mp : 0≤M) (Bp : 0≤B) (Cp : 0≤C)
    (m k Φ : ℝ→ℝ) (ζ : ℝ→ℝ→ℝ) (cf : ContDiff ℝ 1 Φ) (Km Kk Kζ : ℝ≥0)
    (ml : LipschitzOnWith Km m (Icc a b)) (kl : LipschitzOnWith Kk k (Icc a b))
    (zl : ∀ x∈Icc l r,LipschitzOnWith Kζ (fun t=>ζ t x) (Icc a b))
    (zc : ∀ t∈Icc a b,ContinuousOn (ζ t) (Icc l r))
    (Z : ∀ t∈Icc a b,∀ x∈Icc l r,|ζ t x|≤1)
    (mcap : ∀ t∈Icc a b,|m t|≤M) (krange : ∀ t∈Icc a b,k t∈Icc (0:ℝ) K)
    (Fc : ∀ y,|Φ y|≤B) (Btail : ∀ y,|Φ y+y*deriv Φ y/3|≤C) :
    let U := physicalKSHeightSlope φ hφ
    let S := fun q t x=>m t+(k t)^3*Φ (k t*(x-q))
    let F := fun q t x=>ζ t x*(U t x-S q t x)^2/2
    ∃ Kslice Kwin : ℝ≥0,
      (∀ q x,x∈Icc l r→LipschitzOnWith Kslice (fun t=>F q t x) (Icc a b)) ∧
      ∀ q,LipschitzOnWith Kwin (fun t=>∫ x in l..r,F q t x) (Icc a b) := by
  intro U S F
  let box := Icc a b ×ˢ Icc l r
  let J := fun n (w : ℝ×ℝ)=>iteratedDeriv n (U w.1) w.2
  have Bbox : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have sub : box⊆Ioi (0:ℝ) ×ˢ (univ : Set ℝ) :=
    fun w hw=>⟨ap.trans_le hw.1.1,mem_univ _⟩
  have uc : ContinuousOn (Function.uncurry U) box := by
    simpa only [iteratedDeriv_zero,Function.uncurry_def] using (physicalKS_slope_joint_jet φ hφ 0 (by decide)).mono sub
  have jcont (n : ℕ) (hn : n≤4) : ContinuousOn (J n) box :=
    (physicalKS_slope_joint_jet φ hφ n hn).mono sub
  let Ut := fun w : ℝ×ℝ=> -J 4 w-J 2 w-U w.1 w.2*J 1 w
  have utC : ContinuousOn Ut box :=
    (((jcont 4 (by decide)).neg.sub (jcont 2 (by decide))).sub (uc.mul (jcont 1 (by decide))))
  obtain ⟨H,hH⟩ := Bbox.exists_bound_of_continuousOn uc
  obtain ⟨D,hD⟩ := Bbox.exists_bound_of_continuousOn utC
  let H₀ := max 0 H
  let D₀ := max 0 D
  let A := H₀+M+K^3*B
  have Ap : 0≤A := by dsimp only [A,H₀]; positivity
  have UtD (x : ℝ) (hx : x∈Icc l r) (t : ℝ) (ht : t∈Icc a b) :
      HasDerivAt (fun s=>U s x) (Ut (t,x)) t := by
    have H := hasDerivAt_physicalKSHeightSlope_PDE φ hφ (ap.trans_le ht.1) x
    simpa only [Ut,J,iteratedDeriv_one] using H
  have Utl (x : ℝ) (hx : x∈Icc l r) (t s : ℝ) (ht : t∈Icc a b) (hs : s∈Icc a b) :
      |U t x-U s x|≤D₀*|t-s| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz=>(UtD x hx z hz).hasDerivWithinAt)
      (fun z hz=>(hD (z,x) (show (z,x)∈box from ⟨hz,hx⟩)).trans (le_max_right 0 D)) (convex_Icc a b) hs ht
  have vcap (q t x : ℝ) (ht : t∈Icc a b) (hx : x∈Icc l r) : |U t x-S q t x|≤A := by
    have h₀ : |U t x|≤H₀ := by
      exact (show |U t x|≤H from by simpa only [Real.norm_eq_abs,Function.uncurry] using hH (t,x) (show (t,x)∈box from ⟨ht,hx⟩)).trans
        (le_max_right 0 H)
    have hK := pow_le_pow_left₀ (krange t ht).1 (krange t ht).2 3
    have p : |(k t)^3*Φ (k t*(x-q))|≤K^3*B := by
      rw [abs_mul,abs_of_nonneg (pow_nonneg (krange t ht).1 _)]
      exact mul_le_mul hK (Fc _) (abs_nonneg _) (pow_nonneg Kp _)
    have ss := (abs_add_le (m t) ((k t)^3*Φ (k t*(x-q)))).trans (add_le_add (mcap t ht) p)
    exact (abs_sub _ _).trans (by dsimp only [S] at *; dsimp only [A]; linarith only [h₀,ss])
  let D₁ : ℝ := D₀+(Km:ℝ)+3*K^2*C*(Kk:ℝ)
  let Kslice : ℝ≥0 := ⟨((Kζ:ℝ)*A^2+2*A*D₁)/2,by dsimp only [D₁,D₀]; positivity⟩
  let Kwin : ℝ≥0 := ⟨(r-l)*Kslice,mul_nonneg (sub_nonneg.mpr lr) Kslice.coe_nonneg⟩
  have point (q x : ℝ) (hx : x∈Icc l r) : LipschitzOnWith Kslice (fun t=>F q t x) (Icc a b) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht s hs
    have ml' := ml.dist_le_mul t ht s hs
    have kl' := kl.dist_le_mul t ht s hs
    have zl' := (zl x hx).dist_le_mul t ht s hs
    simp only [Real.dist_eq] at ml' kl' zl'
    have root := actual_deep_wing_fixed_phase_amplitude_lip Φ cf Cp Btail x q
      (k t) (krange t ht) (k s) (krange s hs)
    have bound := root.trans (mul_le_mul_of_nonneg_left kl' (show 0≤3*K^2*C by positivity))
    have Sdiff : |S q t x-S q s x|≤((Km:ℝ)+3*K^2*C*Kk)*|t-s| := by
      dsimp only [S]
      rw [show m t+(k t)^3*Φ (k t*(x-q))-(m s+(k s)^3*Φ (k s*(x-q)))=
        (m t-m s)+((k t)^3*Φ (k t*(x-q))-(k s)^3*Φ (k s*(x-q))) by ring]
      exact (abs_add_le _ _).trans (by linarith only [ml',bound])
    let u := U t x-S q t x
    let v := U s x-S q s x
    have e : |u-v|≤D₁*|t-s| := by
      rw [show u-v=(U t x-U s x)-(S q t x-S q s x) by dsimp only [u,v]; ring]
      exact (abs_sub _ _).trans (by dsimp only [D₁]; linarith only [Utl x hx t s ht hs,Sdiff])
    have sqe : |u^2-v^2|≤2*A*(D₁*|t-s|) := by
      rw [show u^2-v^2=(u+v)*(u-v) by ring,abs_mul]
      exact mul_le_mul ((abs_add_le _ _).trans (by linarith only [vcap q t x ht hx,vcap q s x hs hx]))
        e (abs_nonneg _) (by positivity)
    have Fdiff : F q t x-F q s x=((ζ t x-ζ s x)*u^2+ζ s x*(u^2-v^2))/2 := by dsimp only [F,u,v]; ring
    simp only [Real.dist_eq]
    rw [Fdiff,abs_div,abs_of_pos (by norm_num:(0:ℝ)<2)]
    have I₁ : |(ζ t x-ζ s x)*u^2|≤((Kζ:ℝ)*|t-s|)*A^2 := by
      rw [abs_mul,abs_of_nonneg (sq_nonneg u)]
      exact mul_le_mul zl' (sq_le_sq.mpr (by rw [abs_of_nonneg Ap]; exact vcap q t x ht hx))
        (sq_nonneg _) (by positivity)
    have I₂ : |ζ s x*(u^2-v^2)|≤1*(2*A*(D₁*|t-s|)) := by
      rw [abs_mul]
      exact mul_le_mul (Z s hs x hx) sqe (abs_nonneg _) zero_le_one
    change _≤(((Kζ:ℝ)*A^2+2*A*D₁)/2)*|t-s|
    exact (div_le_div_of_nonneg_right ((abs_add_le ..).trans (add_le_add I₁ I₂)) (by norm_num)).trans_eq (by ring)
  refine ⟨Kslice,Kwin,point,?_⟩
  intro q
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht s hs
  have fc (τ : ℝ) (hτ : τ∈Icc a b) : ContinuousOn (F q τ) (Icc l r) := by
    have uC : Continuous (U τ) := (physicalKSHeightSlope_space_contDiff_four φ hφ (ap.trans_le hτ.1)).continuous
    have sC : Continuous (S q τ) := continuous_const.add (continuous_const.mul
      (cf.continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))))
    exact ((zc τ hτ).mul ((uC.sub sC).pow 2).continuousOn).div_const 2
  have fti : IntervalIntegrable (F q t) volume l r := (fc t ht).intervalIntegrable_of_Icc lr
  have fsi : IntervalIntegrable (F q s) volume l r := (fc s hs).intervalIntegrable_of_Icc lr
  simp only [Real.dist_eq]
  rw [←intervalIntegral.integral_sub fti fsi]
  refine (intervalIntegral.abs_integral_le_integral_abs lr).trans ?_
  have est : (∫ x in l..r,|F q t x-F q s x|)≤∫ x in l..r,(Kslice:ℝ)*|t-s| :=
    intervalIntegral.integral_mono_on (μ:=volume) lr (fti.sub fsi).abs intervalIntegrable_const
      (fun x hx=>by simpa only [Real.dist_eq] using (point q x hx).dist_le_mul t ht s hs)
  rw [intervalIntegral.integral_const,smul_eq_mul] at est
  exact est.trans_eq (by change (r-l)*((Kslice:ℝ)*|t-s|)=(r-l)*(Kslice:ℝ)*|t-s|; ring)


end KS.Stability
