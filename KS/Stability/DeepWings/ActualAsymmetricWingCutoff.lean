import KS.Stability.DeepWings.ActualMovingCutoff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- An asymmetric spatial cutoff with a short inner transition and a
wide outer transition. The two transition regions are disjoint. -/
noncomputable def deepWingAsymmetricCutoff (ρ W x : ℝ) : ℝ :=
  Real.smoothTransition (ρ⁻¹*(x-ρ))*Real.smoothTransition ((-(W/4))⁻¹*(x-4*W))

/-- The actual asymmetric cutoff, including its translating copies,
has separate first- and third-jet integral prices. -/
theorem deepWingAsymmetricCutoff_fields {ρ W : ℝ} (rp : 0<ρ) (Wp : 0<W)
    (room : 2*ρ≤W) :
    let η := deepWingAsymmetricCutoff ρ W
    ContDiff ℝ (⊤ : ℕ∞) η ∧
    (∀ x,η x∈Icc (0:ℝ) 1) ∧ (∀ x∈Icc (2*ρ) (15*W/4),η x=1) ∧
    (∀ x∉Icc ρ (4*W),η x=0) ∧
    (∀ n : ℕ,1≤n → Integrable (fun x => |iteratedDeriv n η x|) ∧
      (∫ x,|iteratedDeriv n η x|)≤
        (ρ*(ρ⁻¹)^n+(W/4)*((W/4)⁻¹)^n)*(∫ x,|iteratedDeriv n Real.smoothTransition x|)) := by
  intro η
  let μ : ℝ→ℝ := Real.smoothTransition
  let f := fun x=>μ (ρ⁻¹*(x-ρ))
  let g := fun x=>μ ((-(W/4))⁻¹*(x-4*W))
  have μc : ContDiff ℝ (⊤ : ℕ∞) μ := Real.smoothTransition.contDiff
  have smooth (s t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun x=>μ (s⁻¹*(x-t))) :=
    μc.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have fc := smooth ρ ρ
  have W₀ : 0<W/4 := div_pos Wp (by norm_num)
  have gc := smooth (-(W/4)) (4*W)
  have f1 (x : ℝ) (hx : 2*ρ≤x) : f x=1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [mul_comm,←div_eq_mul_inv]
    exact (le_div_iff₀ rp).mpr (by linarith)
  have g1 (x : ℝ) (hx : x≤15*W/4) : g x=1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [inv_neg,neg_mul,←mul_neg]
    rw [mul_comm,←div_eq_mul_inv]
    exact (le_div_iff₀ W₀).mpr (by linarith)
  refine ⟨fc.mul gc,?_,?_,?_,?_⟩
  · intro x
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)).trans
        (by simpa only [one_mul] using Real.smoothTransition.le_one ((-(W/4))⁻¹*(x-4*W)))⟩
  · intro x hx
    change f x*g x=1
    rw [f1 x hx.1,g1 x hx.2,mul_one]
  · intro x hx
    have split : x<ρ ∨ 4*W<x := by
      by_contra neg
      push Not at neg
      exact hx ⟨neg.1,neg.2⟩
    change f x*g x=0
    rcases split with h|h
    · have h₀ : f x=0 := Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr rp.le) (sub_nonpos.mpr h.le))
      rw [h₀,zero_mul]
    · have h₀ : g x=0 := Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (neg_nonpos.mpr W₀.le)) (sub_nonneg.mpr h.le))
      rw [h₀,mul_zero]
  · intro n hn
    have nr := Nat.ne_of_gt hn
    let J := iteratedDeriv n μ
    have jc : Continuous J := μc.continuous_iteratedDeriv n (by simp)
    have joff (x : ℝ) (hx : x∉Icc (0:ℝ) 1) : J x=0 := by
      have split : x<0 ∨ 1<x := by
        by_contra neg
        push Not at neg
        exact hx ⟨neg.1,neg.2⟩
      obtain ⟨v,hv⟩ : ∃ v : ℝ,μ=ᶠ[𝓝 x] fun _=>v := by
        rcases split with h|h
        · have N : ∀ᶠ y in 𝓝 x,y<0 := Iio_mem_nhds h
          exact ⟨0,N.mono fun y hy=>Real.smoothTransition.zero_of_nonpos hy.le⟩
        · have N : ∀ᶠ y in 𝓝 x,1<y := Ioi_mem_nhds h
          exact ⟨1,N.mono fun y hy=>Real.smoothTransition.one_of_one_le hy.le⟩
      change iteratedDeriv n μ x=0
      rw [hv.iteratedDeriv_eq n,iteratedDeriv_const,ite_eq_right nr]
    have ji : Integrable (fun x => |J x|) :=
      (jc.integrable_of_hasCompactSupport
        (HasCompactSupport.intro (K:=Icc (0:ℝ) 1) isCompact_Icc joff)).abs
    have transform (s t : ℝ) (sp : s≠0) :
        let v := fun x=>μ (s⁻¹*(x-t))
        Integrable (fun x => |iteratedDeriv n v x|) ∧
        (∫ x,|iteratedDeriv n v x|) = |s| * (|s|⁻¹)^n * (∫ x,|J x|) := by
      intro v
      have id (x : ℝ) : iteratedDeriv n v x=(s⁻¹)^n*J (s⁻¹*(x-t)) := by
        let v₀ := fun y : ℝ => μ (s⁻¹*y)
        have shift := congrFun (iteratedDeriv_comp_sub_const (f:=v₀) (n:=n) (s:=t)) x
        have μn : ContDiff ℝ n μ := μc.of_le (by simp)
        have mul' := congrFun (iteratedDeriv_comp_const_mul μn s⁻¹) (x-t)
        exact shift.trans mul'
      have F (x : ℝ) : |iteratedDeriv n v x| = (|s|⁻¹)^n*|J (s⁻¹*(x-t))| := by
        rw [id,abs_mul,abs_pow,abs_inv]
      simp_rw [F]
      have jiS := ji.comp_mul_left' (inv_ne_zero sp)
      have jiT : Integrable (fun x => |J (s⁻¹*(x-t))|) := by
        simp only [sub_eq_add_neg]
        exact (measurePreserving_add_right (volume : Measure ℝ) (-t)).integrable_comp_of_integrable jiS
      refine ⟨jiT.const_mul _,?_⟩
      simp only [sub_eq_add_neg]
      rw [integral_const_mul,integral_add_right_eq_self (fun x => |J (s⁻¹*x)|) (-t),
        Measure.integral_comp_inv_mul_left (fun x => |J x|) s,smul_eq_mul]
      ring
    obtain ⟨fi,fint⟩ := transform ρ ρ rp.ne'
    obtain ⟨gi,gint⟩ := transform (-(W/4)) (4*W) (neg_ne_zero.mpr W₀.ne')
    have price (x : ℝ) : |iteratedDeriv n η x|≤|iteratedDeriv n f x|+|iteratedDeriv n g x| := by
      by_cases hx : x≤2*W
      · have N : ∀ᶠ y in 𝓝 x,y<15*W/4 := Iio_mem_nhds (by linarith only [hx,Wp])
        have same : η=ᶠ[𝓝 x] f := N.mono fun y hy=>by
          change f y*g y=f y
          rw [g1 y hy.le,mul_one]
        rw [same.iteratedDeriv_eq n]
        exact le_add_of_nonneg_right (abs_nonneg _)
      · have N : ∀ᶠ y in 𝓝 x,2*ρ<y := Ioi_mem_nhds (by linarith only [lt_of_not_ge hx,room,Wp])
        have same : η=ᶠ[𝓝 x] g := N.mono fun y hy=>by
          change f y*g y=g y
          rw [f1 y hy.le,one_mul]
        rw [same.iteratedDeriv_eq n]
        exact le_add_of_nonneg_left (abs_nonneg _)
    have sI : Integrable (fun x => |iteratedDeriv n η x|) :=
      (fi.add gi).mono' ((fc.mul gc).continuous_iteratedDeriv n (by simp)).abs.aestronglyMeasurable
        (Eventually.of_forall (fun x=>by rw [Real.norm_eq_abs,abs_abs]; exact price x))
    refine ⟨sI,(integral_mono sI (fi.add gi) price).trans_eq ?_⟩
    have sum := integral_add fi gi
    change (∫ x,|iteratedDeriv n f x|+|iteratedDeriv n g x|)=
      (∫ x,|iteratedDeriv n f x|)+(∫ x,|iteratedDeriv n g x|) at sum
    change (∫ x, |iteratedDeriv n f x| + |iteratedDeriv n g x|) = _
    rw [sum,fint,gint,abs_of_pos rp,abs_neg,abs_of_pos W₀]
    ring

end KS.Stability
