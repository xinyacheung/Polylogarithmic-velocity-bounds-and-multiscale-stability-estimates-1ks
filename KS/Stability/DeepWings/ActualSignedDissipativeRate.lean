import KS.Stability.Estimates.AccumulatedRateGronwall
open Set Filter MeasureTheory
open scoped NNReal Topology
namespace KS.Stability

/-- A signed scalar envelope for an exact time energy density. The
integrating factor is absolutely continuous even for an indicator rate.
The full dissipative term is integrated against that factor. -/
theorem signed_rate_energy_with_dissipation (E G r D : ℝ → ℝ) {a b : ℝ} (ab : a≤b)
    (igr : IntervalIntegrable G volume a b) (irr : IntervalIntegrable r volume a b)
    (idr : IntervalIntegrable D volume a b)
    (balance : ∀ t∈Icc a b,E t-E a=∫ s in a..t,G s)
    (upper : ∀ᵐ t ∂volume.restrict (Ioc a b),G t+D t≤r t*E t) :
    let R := fun t => ∫ s in a..t,r s
    Real.exp (-R b)*E b + (∫ t in a..b,Real.exp (-R t)*D t) ≤ E a := by
  intro R
  let F := fun t => E a+∫ s in a..t,G s
  let C := ∫ t in a..b,|r t|
  let V := fun t => Real.exp (-R t)
  let H := fun t => V t*F t
  have ab' : a∈uIcc a b := left_mem_uIcc
  have sub (t : ℝ) (ht : t∈Icc a b) : uIcc a t⊆uIcc a b := by
    rw [uIcc_of_le ht.1,uIcc_of_le ab]
    exact Icc_subset_Icc_right ht.2
  have cpos : 0≤C := intervalIntegral.integral_nonneg ab fun t _ => abs_nonneg (r t)
  have cut : MapsTo R (uIcc a b) (Icc (-C) C) := by
    intro t ht
    rw [uIcc_of_le ab] at ht
    have est := intervalIntegral.abs_integral_le_integral_abs (μ:=volume) (f:=r) ht.1
    have int₁ := irr.abs.mono_set (sub t ht)
    have int₂ := irr.abs.mono_set (show uIcc t b⊆uIcc a b by
      rw [uIcc_of_le ht.2,uIcc_of_le ab]
      exact Icc_subset_Icc_left ht.1)
    have add := intervalIntegral.integral_add_adjacent_intervals int₁ int₂
    have nonneg : 0≤∫ x in t..b,|r x| := intervalIntegral.integral_nonneg ht.2 fun x _ => abs_nonneg _
    apply abs_le.mp
    change |∫ s in a..t,r s|≤C
    dsimp only [C]
    linarith only [est,add,nonneg]
  have hR : AbsolutelyContinuousOnInterval R a b := irr.absolutelyContinuousOnInterval_intervalIntegral ab'
  have hF : AbsolutelyContinuousOnInterval F a b :=
    ((LipschitzWith.const (α:=ℝ) (E a)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (igr.absolutelyContinuousOnInterval_intervalIntegral ab')
  have expDer (x : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
    have d : HasDerivAt (fun y : ℝ=>-y) (-1) x := (hasDerivAt_id x).neg
    simpa only [mul_neg,mul_one] using d.exp
  let k : ℝ≥0 := ⟨Real.exp C, Real.exp_nonneg C⟩
  have ve : LipschitzOnWith k (fun y : ℝ=>Real.exp (-y)) (Icc (-C) C) := by
    apply (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun x _ => (expDer x).hasDerivWithinAt)
    intro x hx
    have xx : -x≤C := by linarith only [hx.1]
    have hn : ‖-Real.exp (-x)‖≤Real.exp C := by
      rw [norm_neg,Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_exp.mpr xx
    exact_mod_cast hn
  have hV : AbsolutelyContinuousOnInterval V a b :=
    ve.comp_absolutelyContinuousOnInterval cut hR
  have hH : AbsolutelyContinuousOnInterval H a b := hV.fun_mul hF
  have dI := idr.continuousOn_mul hV.continuousOn
  have nonpos : ∀ᵐ t ∂volume.restrict (Ioc a b),deriv H t+V t*D t≤0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae irr.ae_hasDerivAt_integral,ae_restrict_of_ae igr.ae_hasDerivAt_integral,upper]
      with t ht dr dg pay
    have ht' : t∈uIcc a b := by rw [uIcc_of_le ab]; exact ⟨ht.1.le,ht.2⟩
    have dR : HasDerivAt R (r t) t := dr ht' a ab'
    have dF : HasDerivAt F (G t) t := (dg ht' a ab').const_add (E a)
    have dH := (dR.neg.exp.fun_mul dF).deriv
    have eq : F t=E t := by dsimp only [F]; linarith only [balance t ⟨ht.1.le,ht.2⟩]
    change deriv H t=V t*(-r t)*F t+V t*G t at dH
    rw [dH,eq]
    have p := mul_le_mul_of_nonneg_left pay (show 0≤V t from Real.exp_nonneg _)
    linarith only [p]
  have sumI : IntervalIntegrable (fun t=>deriv H t+V t*D t) volume a b :=
    hH.intervalIntegrable_deriv.add dI
  have paid : (∫ t in a..b,deriv H t+V t*D t)≤0 := by
    rw [intervalIntegral.integral_of_le ab]
    exact integral_nonpos_of_ae nonpos
  rw [intervalIntegral.integral_add hH.intervalIntegrable_deriv dI,hH.integral_deriv_eq_sub] at paid
  have h0 : H a=E a := by simp [H,V,R,F]
  have hb : H b=Real.exp (-R b)*E b := by
    change V b*F b=V b*E b
    congr 1
    dsimp only [F]
    linarith only [balance b ⟨ab,le_rfl⟩]
  change Real.exp (-R b)*E b+(∫ t in a..b,V t*D t)≤E a
  linarith only [paid,h0,hb]


end KS.Stability
