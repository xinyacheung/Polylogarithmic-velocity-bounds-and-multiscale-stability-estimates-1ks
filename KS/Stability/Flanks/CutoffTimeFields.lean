import KS.Stability.Flanks.ShapeCutoffMass
open Set MeasureTheory Filter SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- All time slices use translates of a single smooth square;
at differentiability times the translation derivative has the same
velocity as the actual lab marker. -/
theorem macro_flank_cutoff_time_fields {a b rad h V : ℝ} (rp : 0<rad) (hp : 0<h)
    (vp : 0<V) (wide : 40*h*V≤rad) (lab : ℝ→ℝ) (K:ℝ≥0)
    (lip : LipschitzOnWith K lab (Icc a b)) :
    let ψ:=fun t=>macroFlankShapeCutoff rad (lab t)
    let ζ:=fun t x=>(ψ t x)^2
    (∃ L:ℝ≥0,∀ x,LipschitzOnWith L (fun t=>ζ t x) (Icc a b)) ∧
    (∀ t,Continuous (ζ t)) ∧ (∀ t x,|ζ t x|≤1) ∧
    ContinuousOn (Function.uncurry ζ) (Icc a b ×ˢ (univ:Set ℝ)) ∧
    ∀ t v,HasDerivAt lab v t → ∀ x,HasDerivAt (fun s=>ζ s x) (-v*deriv (ζ t) x) t := by
  intro ψ ζ
  obtain ⟨_,_,test⟩:=macro_flank_shape_cutoff
  obtain ⟨sc,ck,_,_,_,_,_,_⟩:=test rp hp vp wide 0
  let f:=fun y=>(macroFlankShapeCutoff rad 0 y)^2
  have fc : ContDiff ℝ (⊤ : ℕ∞) f:=sc.pow 2
  have ck₂ : HasCompactSupport f:=by simpa only [f,pow_two,Pi.mul_def] using ck.mul_right (f':=macroFlankShapeCutoff rad 0)
  obtain ⟨M,cap⟩:=ck₂.deriv.exists_bound_of_continuous (fc.continuous_deriv (by simp))
  let J:ℝ≥0:=⟨max 0 M,le_max_left ..⟩
  have fl : LipschitzWith J f:=by
    apply lipschitzWith_of_nnnorm_deriv_le (fc.differentiable (by simp))
    intro x;exact_mod_cast (cap x).trans (le_max_right 0 M)
  have eq (s x : ℝ) : ζ s x=f (x-lab s):=by simp only [ζ,ψ,f,macroFlankShapeCutoff,sub_zero]
  have con (t : ℝ) : Continuous (ζ t):=by
    rw [funext (eq t)]
    exact fc.continuous.comp (continuous_id.sub continuous_const)
  refine ⟨⟨J*K,fun x=>LipschitzOnWith.of_dist_le_mul ?_⟩,con,?_,?_,?_⟩
  · intro t ht u hu
    simp only [eq]
    have H:=fl.dist_le_mul (x-lab t) (x-lab u)
    have e : dist (x-lab t) (x-lab u)=dist (lab t) (lab u):=by simp only [Real.dist_eq];rw [show x-lab t-(x-lab u)=lab u-lab t by ring,abs_sub_comm]
    rw [e] at H
    exact (H.trans (mul_le_mul_of_nonneg_left (lip.dist_le_mul t ht u hu) J.coe_nonneg)).trans_eq (by push_cast;ring)
  · intro t x
    have H:=(test rp hp vp wide (lab t)).2.2.1 x
    exact (abs_of_nonneg (sq_nonneg _)).trans_le (pow_le_one₀ H.1 H.2)
  · have L : ContinuousOn (fun q : ℝ×ℝ=>lab q.1) (Icc a b ×ˢ (univ:Set ℝ)):=lip.continuousOn.comp continuous_fst.continuousOn (fun q hq=>hq.1)
    have H:=fc.continuous.comp_continuousOn (continuous_snd.continuousOn.sub L)
    exact H.congr (fun q _=>(eq q.1 q.2))
  · intro t v d x
    have D:=((fc.differentiable (by simp) (x-lab t)).hasDerivAt)
    have S:=D.comp x ((hasDerivAt_id x).sub_const (lab t))
    have T:=D.comp t (d.const_sub x)
    have sD : deriv (ζ t) x=deriv f (x-lab t):=by
      rw [funext (eq t)]
      simpa only [Function.comp_def,id_eq,mul_one] using S.deriv
    rw [sD]
    simpa only [show (fun s=>ζ s x)=(fun s=>f (x-lab s)) from funext (fun s=>eq s x),Function.comp_def,mul_neg,mul_comm] using T
end KS.Stability
