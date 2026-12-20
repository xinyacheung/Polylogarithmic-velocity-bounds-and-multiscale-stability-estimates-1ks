import KS.Stability.DeepWings.ActualAsymmetricWingCutoff

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- The actual test on a moving wing. The same compactly supported
spatial test supplies its transport bound, plateau, active-foot
buffer sets, and first/third derivative prices on the closed slab. -/
theorem actual_deep_wing_moving_asymmetric_test {a b c d ρ W s : ℝ}
    (ab : a≤b) (cd : c≤d) (rp : 0<ρ) (Wp : 0<W) (room : 2*ρ≤W) (hs : |s|=1)
    (z : ℝ→ℝ) (K : ℝ≥0) (zL : LipschitzWith K z)
    (guard : ∀ t∈Icc a b,∀ x,s*(x-z t)∈Icc ρ (4*W) → x∈Ioo c d) :
    let η := deepWingAsymmetricCutoff ρ W
    let ζ := fun w : ℝ×ℝ=>η (s*(w.2-z w.1))
    let Zt := fun w : ℝ×ℝ=>deriv (fun t=>ζ (t,w.2)) w.1
    let Zx := fun w : ℝ×ℝ=>deriv (fun x=>ζ (w.1,x)) w.2
    let box := Icc a b ×ˢ Icc c d
    Continuous ζ ∧
    (∀ x,AbsolutelyContinuousOnInterval (fun t=>ζ (t,x)) a b) ∧
    BoundedMeasurableOnRect box Zt ∧ BoundedMeasurableOnRect box Zx ∧
    (∀ᵐ t ∂volume.restrict (Ioc a b),∀ x, |Zt (t,x)|≤(K:ℝ)*|Zx (t,x)|) ∧
    (∀ t,ContDiff ℝ (⊤ : ℕ∞) (fun x=>ζ (t,x))) ∧
    (∀ t x,ζ (t,x)∈Icc (0:ℝ) 1) ∧
    (∀ t x,s*(x-z t)∈Icc (2*ρ) (15*W/4) → ζ (t,x)=1) ∧
    (∀ t x,s*(x-z t)∉Icc ρ (4*W) → ∀ n,iteratedDeriv n (fun y=>ζ (t,y)) x=0) ∧
    (∀ t∈Icc a b,(∫ x in c..d,ζ (t,x))≤4*W) ∧
    (∀ t∈Icc a b,∀ n:ℕ,1≤n →
      (∫ x in c..d, |iteratedDeriv n (fun y=>ζ (t,y)) x|)≤
        (ρ*(ρ⁻¹)^n+(W/4)*((W/4)⁻¹)^n)*(∫ x, |iteratedDeriv n Real.smoothTransition x|)) := by
  intro η ζ Zt Zx box
  obtain ⟨smooth,range,flat,off,cost⟩:=deepWingAsymmetricCutoff_fields rp Wp room
  have Kη : HasCompactSupport η := HasCompactSupport.intro (K:=Icc ρ (4*W)) isCompact_Icc off
  obtain ⟨J,cJ⟩:=Kη.deriv.exists_bound_of_continuous (smooth.continuous_deriv (by simp))
  let J₀ : ℝ≥0 := ⟨max 0 J,le_max_left _ _⟩
  have L : LipschitzWith J₀ η := by
    apply lipschitzWith_of_nnnorm_deriv_le (smooth.differentiable (by simp))
    intro x
    exact_mod_cast (cJ x).trans (le_max_right 0 J)
  let η₀ := fun x : ℝ=>η (s*x)
  have L₀ : LipschitzWith 1 (fun x : ℝ=>s*x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq,NNReal.coe_one,one_mul]
    rw [←mul_sub,abs_mul,hs,one_mul]
  have L₁ : LipschitzWith J₀ η₀ := by
    change LipschitzWith J₀ (η ∘ (fun x : ℝ=>s*x))
    simpa only [mul_one] using L.comp L₀
  have C₀ : ContDiff ℝ (⊤ : ℕ∞) η₀ := smooth.comp (contDiff_const.mul contDiff_id)
  obtain ⟨aC,bC,bt,bx,move⟩:=
    actual_deep_wing_moving_cutoff ab η₀ z (C₀.of_le (by simp)) K J₀ L₁ zL
  have qt (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun x=>ζ (t,x)) := by
    change ContDiff ℝ (⊤ : ℕ∞) (η₀ ∘ (fun x : ℝ=>x-z t))
    exact C₀.comp (contDiff_id.sub contDiff_const)
  have out (t x : ℝ) (hx : s*(x-z t)∉Icc ρ (4*W)) :
      ∀ n,iteratedDeriv n (fun y=>ζ (t,y)) x=0 := by
    have H : ∀ᶠ y in 𝓝 x,s*(y-z t)∉Icc ρ (4*W) :=
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousAt.preimage_mem_nhds
        (isClosed_Icc.isOpen_compl.mem_nhds hx)
    have E : (fun y=>ζ (t,y))=ᶠ[𝓝 x] fun _=>0 := H.mono fun _ hy=>off _ hy
    intro n
    rw [E.iteratedDeriv_eq n]
    simp
  refine ⟨aC,bC,bt,bx,move.mono (fun _ h x=>(h x).2),qt,
    fun t x=>range _,fun t x h=>flat _ h,out,?_,?_⟩
  · intro t ht
    let S := (fun x : ℝ=>s*(x-z t)) ⁻¹' Icc ρ (4*W)
    have s_eq : s=1 ∨ s= -1 := by
      by_cases h : 0≤s
      · exact Or.inl (by rwa [abs_of_nonneg h] at hs)
      · exact Or.inr (by rw [abs_of_neg (lt_of_not_ge h)] at hs; linarith)
    have span : ∃ ℓ r : ℝ,S=Icc ℓ r ∧ r-ℓ=4*W-ρ := by
      rcases s_eq with st|st
      · refine ⟨z t+ρ,z t+4*W,?_ ,by ring⟩
        ext x
        change (ρ≤s*(x-z t) ∧ s*(x-z t)≤4*W) ↔ (_≤x ∧ x≤_)
        rw [st,one_mul]
        constructor <;> intro H <;> exact ⟨by linarith only [H.1],by linarith only [H.2]⟩
      · refine ⟨z t-4*W,z t-ρ,?_ ,by ring⟩
        ext x
        change (ρ≤s*(x-z t) ∧ s*(x-z t)≤4*W) ↔ (_≤x ∧ x≤_)
        rw [st,neg_one_mul]
        constructor <;> intro H <;> exact ⟨by linarith only [H.2],by linarith only [H.1]⟩
    obtain ⟨ℓ,r,e,diff⟩ := span
    have d0 : ℓ≤r := by linarith only [diff,room,Wp]
    rw [intervalIntegral.integral_of_le cd,←integral_Icc_eq_integral_Ioc]
    have Q : ∀ x∈Icc c d,ζ (t,x)≤S.indicator (fun _=>1) x := by
      intro x _
      by_cases h : x∈S
      · rw [indicator_of_mem h]; exact (range _).2
      · rw [indicator_of_notMem h]
        exact le_of_eq (off _ h)
    have B : IntegrableOn (fun x=>ζ (t,x)) (Icc c d) volume := (qt t).continuous.integrableOn_Icc
    have C : IntegrableOn (S.indicator (fun _=>(1:ℝ))) (Icc c d) volume := by
      rw [e]
      exact ((integrable_indicator_iff measurableSet_Icc).2
        ((continuous_const : Continuous (fun _ : ℝ=>(1:ℝ))).integrableOn_Icc)).integrableOn
    have leq := setIntegral_mono_on B C measurableSet_Icc Q
    have sub : S⊆Icc c d := fun x hx=>Ioo_subset_Icc_self (guard t ht x hx)
    rw [setIntegral_indicator (by rw [e]; exact measurableSet_Icc), inter_eq_right.mpr sub,e,
      integral_const,Measure.real,Measure.restrict_apply_univ,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr d0),
      smul_eq_mul,mul_one,diff] at leq
    exact leq.trans (sub_le_self _ rp.le)
  · intro t ht n hn
    obtain ⟨_,costN⟩ := cost n hn
    let F := fun y : ℝ=> |iteratedDeriv n η y|
    have eq (x : ℝ) : |iteratedDeriv n (fun y=>ζ (t,y)) x|=F (s*(x-z t)) := by
      let F₀ := fun y : ℝ=>η (s*y)
      have p := congrFun (iteratedDeriv_comp_sub_const (f:=F₀) (n:=n) (s:=z t)) x
      have ηn : ContDiff ℝ n η := smooth.of_le (by simp)
      have m := congrFun (iteratedDeriv_comp_const_mul ηn s) (x-z t)
      change |iteratedDeriv n (fun y=>F₀ (y-z t)) x|=_
      rw [p,m,abs_mul,abs_pow,hs,one_pow,one_mul]
    simp_rw [eq]
    have sp : s≠0 := by intro hf; simp [hf] at hs
    have fi : Integrable F := (cost n hn).1
    have fiS := fi.comp_mul_left' sp
    have fiT : Integrable (fun x=>F (s*(x-z t))) := fiS.comp_sub_right _
    rw [intervalIntegral.integral_of_le cd]
    refine (setIntegral_le_integral (s:=Ioc c d) fiT (Eventually.of_forall (fun _=>abs_nonneg _))).trans ?_
    have int := Measure.integral_comp_mul_left F s
    rw [abs_inv,hs,inv_one,one_smul] at int
    simp only [sub_eq_add_neg]
    rw [integral_add_right_eq_self (fun x=>F (s*x)) (-(z t)),int]
    exact costN

end KS.Stability
