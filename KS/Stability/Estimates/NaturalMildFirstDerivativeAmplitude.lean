import KS.Stability.PhysicalSpace.ShortEvolutionAmplitude
import KS.Stability.Estimates.NaturalTimeAmplitude
import KS.Regularity.H2TailRestart
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace KS.Stability

/-- On the original unweighted W34 mild trajectory, use the actual
positive-time restart and the short derivative kernels. The short
window's amplitude hypothesis is physical and global in space.
This is the first staggered derivative estimate before localization. -/
theorem unweighted_mild_first_derivative_amplitude :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a T : ℝ≥0) (ha : 0 < a) (_haT : a ≤ T)
      (f : L2) (u : Trajectory T) (_ : IsWeightedMildSolution 0 T f u)
      (t : Icc (a : ℝ) (T : ℝ)) (_ : (a : ℝ) < t) (_ : (t : ℝ)-(a : ℝ) ≤ 1)
      (A : ℝ) (_ : 0 ≤ A),
      let U := mildH2TrajectoryFrom 0 a T ha f u
      (∀ s : Icc (a : ℝ) (T : ℝ), (s : ℝ) ≤ t → ∀ x, ‖h2Representative0 (U s) x‖ ≤ A) →
      ∀ᵐ x ∂volume,
        ‖h2D1 (U t) x‖ ≤ C*A*((t : ℝ)-(a : ℝ))^(-(1/4) : ℝ)+
          2*C*A^2*((t : ℝ)-(a : ℝ))^(1/2 : ℝ) := by
  obtain ⟨C,hC,H⟩ := physical_short_evolution_amplitude
  refine ⟨C,hC,?_⟩
  intro a T ha haT f u hu t hat ht₁ A hA
  dsimp only
  intro hUa
  let U := mildH2TrajectoryFrom 0 a T ha f u
  let h := (t : ℝ)-(a : ℝ)
  let a₀ := h2TailStartTime haT
  let g := h2TailSquareData h2ToL2 U
  let F := tailDerivativeIntegrand 0 (fun r => evolutionD2 0 r.val r.property) haT g (t : ℝ)
  have hh : 0 < h := sub_pos.mpr hat
  have helt : 0 < h2TailElapsed t := hh
  have he₁ : h2TailElapsed t ≤ 1 := ht₁
  have hEq : h2D1 (U t) =
      evolutionD1 0 (h2TailElapsed t) helt (h2ToL2 (U a₀)) -
        ∫ s in (a : ℝ)..(t : ℝ), F s := by
    have H := congrArg (fun V : C(Icc (a : ℝ) (T : ℝ), H2) => h2D1 (V t))
      (h2TailRestart_eq_mildH2TrajectoryFrom 0 a T ha haT f u hu)
    change h2D1 (h2TailRestart 0 haT U t) = h2D1 (U t) at H
    rw [h2TailRestart_apply,map_sub,h2D1_evolutionH2,
      ← evolutionD1_h2ToL2 0 (h2TailElapsed t) helt,h2D1_h2TailIntegral] at H
    exact H.symm
  let data := fun x => h2Representative0 (U a₀) x
  have hData : data =ᵐ[volume] h2ToL2 (U a₀) := h2Representative0_ae _
  have hDL : MemLp data 2 volume := (Lp.memLp (h2ToL2 (U a₀))).ae_eq hData.symm
  have eData : hDL.toLp data = h2ToL2 (U a₀) := Lp.ext (hDL.coeFn_toLp.trans hData)
  have hStart (x : ℝ) : ‖data x‖ ≤ A := hUa a₀ t.property.1 x
  have hLin := (H (h2TailElapsed t) helt he₁ data hDL A hA hStart).2.1
  rw [eData] at hLin
  have hFi : IntervalIntegrable F volume (a : ℝ) (t : ℝ) :=
    intervalIntegrable_tailDerivativeIntegrand 0 h2D1
      (fun r => evolutionD2 0 r.val r.property)
      (fun r => h2D1_evolutionD1ToH2 0 r.val r.property) haT g t
  let J := Ioc (a : ℝ) (t : ℝ)
  let μ : Measure ℝ := volume.restrict J
  let b := fun s : ℝ => C*A^2*((t : ℝ)-s)^(-(1/2) : ℝ)
  have hbi₀ : IntervalIntegrable (fun s : ℝ => ((t : ℝ)-s)^(-(1/2) : ℝ)) volume (a : ℝ) (t : ℝ) := by
    have H : IntervalIntegrable (fun x : ℝ => x^(-(1/2) : ℝ)) volume h 0 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have H' := H.comp_sub_left (t : ℝ)
    have eh : (t : ℝ)-h = (a : ℝ) := by dsimp only [h]; ring
    simpa only [eh,sub_zero] using H'
  have hbi : IntervalIntegrable b volume (a : ℝ) (t : ℝ) := hbi₀.const_mul (C*A^2)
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
    let d := fun x => (h2Representative0 (U s₀) x)^2
    have hr : (r.val : ℝ) = (t : ℝ)-s := rfl
    have hr₁ : r.val ≤ 1 := by exact_mod_cast (show (r.val : ℝ) ≤ 1 by rw [hr]; linarith [hs.1.le])
    have hd : d =ᵐ[volume] g s₀ := by
      rw [h2TailSquareData_apply]
      filter_upwards [h2Representative0_ae (U s₀),coeFn_h2ToL2_h2Mul (U s₀) (U s₀)] with x he hp
      dsimp only [d]
      rw [he,hp,pow_two]
    have hdl : MemLp d 2 volume := (Lp.memLp (g s₀)).ae_eq hd.symm
    have ed : hdl.toLp d = g s₀ := Lp.ext (hdl.coeFn_toLp.trans hd)
    have hDa (x : ℝ) : ‖d x‖ ≤ A^2 := by
      rw [show ‖d x‖ = ‖h2Representative0 (U s₀) x‖^2 by simp only [d,norm_pow]]
      exact pow_le_pow_left₀ (norm_nonneg _) (hUa s₀ hs.2 x) 2
    have hDU := (H r.val r.property hr₁ d hdl (A^2) (sq_nonneg _) hDa).2.2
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
  have eb : (∫ s in (a : ℝ)..(t : ℝ), b s) = 2*C*A^2*h^(1/2 : ℝ) := by
    dsimp only [b]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^(-(1/2) : ℝ)) (t : ℝ),
      sub_self,integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1/2)))]
    have e : -(1/2 : ℝ)+1 = 1/2 := by norm_num
    rw [e,Real.zero_rpow (by norm_num),sub_zero]
    change _ = 2*C*A^2*h^(1/2 : ℝ)
    ring
  rw [eb] at hForcing
  rw [hEq]
  filter_upwards [Lp.coeFn_sub
    (evolutionD1 0 (h2TailElapsed t) helt (h2ToL2 (U a₀)))
    (∫ s in (a : ℝ)..(t : ℝ), F s),hLin,hForcing] with x hx h1 h2
  rw [hx]
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)


end KS.Stability
