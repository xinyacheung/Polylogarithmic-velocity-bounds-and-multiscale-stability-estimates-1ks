import KS.Stability.Estimates.NaturalMildFirstDerivativeAmplitude

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace KS.Stability

/-- Use one short-age Duhamel step with one derivative on the homogeneous
input and two on the nonlinear integrand. The data are allowed to be L²
classes, so later iterations can use the derivative of the true product
without changing the original trajectory. -/
theorem short_staggered_Duhamel_amplitude :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a T : ℝ≥0) (haT : a ≤ T)
      (t : Icc (a : ℝ) (T : ℝ)) (hat : (a : ℝ) < t) (_ : (t : ℝ)-(a : ℝ) ≤ 1)
      (f : L2) (g : C(Icc (a : ℝ) (T : ℝ),L2))
      (L N : ℝ) (_ : 0 ≤ L) (_ : 0 ≤ N)
      (_hf : ∀ᵐ x ∂volume, ‖f x‖ ≤ L)
      (_hg : ∀ s : Icc (a : ℝ) (T : ℝ), (s : ℝ) < t → ∀ᵐ x ∂volume, ‖g s x‖ ≤ N),
      let h := (t : ℝ)-(a : ℝ)
      let E := evolutionD1 0 (h2TailElapsed t) (show 0 < h2TailElapsed t from sub_pos.mpr hat) f
      let F := tailDerivativeIntegrand 0 (fun r => evolutionD2 0 r.val r.property) haT g (t : ℝ)
      ∀ᵐ x ∂volume, ‖(E - ∫ s in (a : ℝ)..(t : ℝ), F s) x‖ ≤
        C*L*h^(-(1/4) : ℝ)+2*C*N*h^(1/2 : ℝ) := by
  obtain ⟨C,hC,H⟩ := physical_short_evolution_amplitude
  refine ⟨C,hC,?_⟩
  intro a T haT t hat ht₁ f g L N hL hN hf hg
  dsimp only
  let h := (t : ℝ)-(a : ℝ)
  let F := tailDerivativeIntegrand 0 (fun r => evolutionD2 0 r.val r.property) haT g (t : ℝ)
  have hh : 0 < h := sub_pos.mpr hat
  have helt : 0 < h2TailElapsed t := hh
  have he₁ : h2TailElapsed t ≤ 1 := ht₁
  have bounded (f₀ : L2) (B : ℝ) (hB : 0 ≤ B)
      (hf₀ : ∀ᵐ x ∂volume, ‖f₀ x‖ ≤ B) :
      ∃ (d : ℝ → ℂ) (hd : MemLp d 2 volume),
        hd.toLp d = f₀ ∧ ∀ x, ‖d x‖ ≤ B := by
    let d := fun x => if ‖f₀ x‖ ≤ B then f₀ x else 0
    have e : d =ᵐ[volume] f₀ := hf₀.mono fun x hx => ite_eq_left hx
    have hd := (Lp.memLp f₀).ae_eq e.symm
    refine ⟨d,hd,Lp.ext (hd.coeFn_toLp.trans e),fun x => ?_⟩
    dsimp only [d]
    split_ifs with h
    · exact h
    · simpa using hB
  obtain ⟨f₀,hf₀,ef,hf₀B⟩ := bounded f L hL hf
  have hLin := (H (h2TailElapsed t) helt he₁ f₀ hf₀ L hL hf₀B).2.1
  rw [ef] at hLin
  have hFi : IntervalIntegrable F volume (a : ℝ) (t : ℝ) :=
    intervalIntegrable_tailDerivativeIntegrand 0 h2D1
      (fun r => evolutionD2 0 r.val r.property)
      (fun r => h2D1_evolutionD1ToH2 0 r.val r.property) haT g t
  let J := Ioc (a : ℝ) (t : ℝ)
  let μ : Measure ℝ := volume.restrict J
  let b := fun s : ℝ => C*N*((t : ℝ)-s)^(-(1/2) : ℝ)
  have hbi₀ : IntervalIntegrable (fun s : ℝ => ((t : ℝ)-s)^(-(1/2) : ℝ)) volume (a : ℝ) (t : ℝ) := by
    have H : IntervalIntegrable (fun x : ℝ => x^(-(1/2) : ℝ)) volume h 0 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have H' := H.comp_sub_left (t : ℝ)
    have eh : (t : ℝ)-h = (a : ℝ) := by dsimp only [h]; ring
    simpa only [eh,sub_zero] using H'
  have hbi : IntervalIntegrable b volume (a : ℝ) (t : ℝ) := hbi₀.const_mul (C*N)
  have hB : ∀ᵐ s ∂μ, ∀ᵐ x ∂volume, ‖F s x‖ ≤ b s := by
    change ∀ᵐ s ∂(volume.restrict J), _
    rw [ae_restrict_iff' measurableSet_Ioc]
    have he : ∀ᵐ s ∂volume, s ≠ (t : ℝ) := by rw [ae_iff]; simp
    filter_upwards [he] with s hst
    intro hs
    have hs' : s < (t : ℝ) := lt_of_le_of_ne hs.2 hst
    have hS : s ∈ Icc (a : ℝ) (T : ℝ) := ⟨hs.1.le,hs.2.trans t.property.2⟩
    let s₀ : Icc (a : ℝ) (T : ℝ) := ⟨s,hS⟩
    let r := positiveTimeOfReal ⟨(t : ℝ)-s,sub_pos.mpr hs'⟩

    have hr : (r.val : ℝ) = (t : ℝ)-s := rfl
    have hr₁ : r.val ≤ 1 := by exact_mod_cast (show (r.val : ℝ) ≤ 1 by rw [hr]; linarith [hs.1.le])
    obtain ⟨d,hdl,ed,hDa⟩ := bounded (g s₀) N hN (hg s₀ hs')
    have hDU := (H r.val r.property hr₁ d hdl N hN hDa).2.2
    rw [ed,hr] at hDU
    change ∀ᵐ x ∂volume, ‖(tailDerivativeIntegrand 0 _ haT g (t : ℝ) s) x‖ ≤ b s
    rw [tailDerivativeIntegrand_of_mem 0 _ haT g _ s hS hs',zero_mul,Real.exp_zero,one_smul]
    exact hDU
  have hμ : μ univ = ENNReal.ofReal h := by
    simp [μ,J,Measure.restrict_apply,Real.volume_Ioc,h]
  have : IsFiniteMeasure μ := ⟨by rw [hμ]; simp⟩
  have : NeZero μ := ⟨by
    intro hzero; apply (ENNReal.ofReal_pos.mpr hh).ne'; simpa [hzero] using hμ.symm⟩
  have HFin := l2_integral_amplitude_of_finite_measure μ F b hFi.1 hbi.1 hB
  have hForcing : ∀ᵐ x ∂volume,
      ‖(∫ s in (a : ℝ)..(t : ℝ), F s) x‖ ≤ ∫ s in (a : ℝ)..(t : ℝ), b s := by
    simpa only [intervalIntegral.integral_of_le hat.le] using HFin
  have eb : (∫ s in (a : ℝ)..(t : ℝ), b s) = 2*C*N*h^(1/2 : ℝ) := by
    dsimp only [b]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^(-(1/2) : ℝ)) (t : ℝ),
      sub_self,integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1/2)))]
    have e : -(1/2 : ℝ)+1 = 1/2 := by norm_num
    rw [e,Real.zero_rpow (by norm_num),sub_zero]
    change _ = 2*C*N*h^(1/2 : ℝ)
    ring
  rw [eb] at hForcing

  filter_upwards [Lp.coeFn_sub
    (evolutionD1 0 (h2TailElapsed t) helt f)
    (∫ s in (a : ℝ)..(t : ℝ), F s),hLin,hForcing] with x hx h1 h2
  rw [hx]
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)


end KS.Stability


