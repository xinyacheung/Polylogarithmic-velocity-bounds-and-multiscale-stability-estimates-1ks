import KS.Stability.Clamped.PhysicalEnergy
import KS.Stability.Clamped.IntegratedEnergy
open Set MeasureTheory
open scoped NNReal ContDiff
namespace KS.Stability
variable {n : ℕ} {T : ℝ≥0}

theorem physical_galerkin_uniform_energy (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (hs : 0 < s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0 < d t)
    (v e : ℝ) (b : Fin n → ℝ → ℝ) (hb : ∀ j, ContDiff ℝ 2 (b j))
    (h₀ : ∀ j,b j 0=0) (h₁ : ∀ j,b j 1=0)
    (hGram : ∀ i j,(∫ y in (0:ℝ)..1,b j y*b i y) = if i=j then 1 else 0)
    (M : ℝ) (hM : ∀ t : TimeInterval T,∀ y ∈ Icc (0:ℝ) 1,
      deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y) ≤ M) (c : Fin n → ℝ) :
    let U := pulledPhysicalSlope φ hφ s hs l d
    let a := fun i j => clampedEntry d hd U v e (b j) (b i) (hb j) (hb i)
    ∃ X : ℝ → Fin n → ℝ, X 0=c ∧
      (∀ t : TimeInterval T,∀ i,HasDerivAt (fun r => X r i) (∑ j,a i j t*X t.val j) t.val) ∧
      ∀ t : TimeInterval T, Real.exp (-(1+M)*t.val)*(∑ i,(X t.val i)^2) +
        (∫ r in (0:ℝ)..t.val, Real.exp (-(1+M)*r)*
          ((d (projIcc 0 T.val T.property r))⁻¹^4 *
            ∫ y in (0:ℝ)..1,(∑ i,X (projIcc 0 T.val T.property r).val i*iteratedDeriv 2 (b i) y)^2)) ≤
        ∑ i,(c i)^2 := by
  intro U a
  obtain ⟨X,h0,h⟩ := physical_clamped_finite_evolution φ hφ s hs l d hd v e b hb c
  refine ⟨X,h0,h,?_⟩
  let θ := projIcc 0 T.val T.property
  let E := fun r => ∑ i,(X r i)^2
  let D := fun r => 2*∑ i,X r i*(∑ j,a i j (θ r)*X r j)
  let V := fun (t : TimeInterval T) y => ∑ i,X t.val i*iteratedDeriv 2 (b i) y
  have HC (i : Fin n) : Continuous (fun t : TimeInterval T => X t.val i) :=
    continuous_iff_continuousAt.mpr (fun t => (h t i).continuousAt.comp continuous_subtype_val.continuousAt)
  have HV : Continuous V.uncurry := by
    exact continuous_finsetSum _ (fun i _ => ((HC i).comp continuous_fst).mul
      (((hb i).continuous_iteratedDeriv' 2).comp continuous_snd))
  let G₀ : C(TimeInterval T,ℝ) := ⟨fun t => (d t)⁻¹^4*∫ y in (0:ℝ)..1,(V t y)^2,
    ((d.continuous.inv₀ (fun t => (hd t).ne')).pow 4).mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) (HV.pow 2) 0 1)⟩
  let G : C(ℝ,ℝ) := ⟨fun r => G₀ (θ r),G₀.continuous.comp continuous_projIcc⟩
  have dE (r : ℝ) (hr : r ∈ Icc 0 T.val) : HasDerivAt E (D r) r := by
    let t : TimeInterval T := ⟨r,hr⟩
    change HasDerivAt E (2*∑ i,X r i*(∑ j,a i j (projIcc 0 T.val T.property r)*X r j)) r
    rw [projIcc_of_mem T.property hr]
    exact coefficient_energy_derivative X r _ (h t)
  have bound (r : ℝ) (hr : r ∈ Icc 0 T.val) : D r+G r ≤ (1+M)*E r := by
    let t : TimeInterval T := ⟨r,hr⟩
    let F := fun y => ∑ i,X r i*b i y
    have H := physical_section_energy φ hφ s hs l d hd v e b hb h₀ h₁ t (X r) M (hM t)
    have hF : ContDiff ℝ 2 F := by dsimp [F]; fun_prop (disch := assumption)
    have jets (y : ℝ) : iteratedDeriv 2 F y=V t y := by
      let z := fun i y => X r i*b i y
      have hz i : ContDiff ℝ 2 (z i) := contDiff_const.mul (hb i)
      change iteratedDeriv 2 (fun u => ∑ i,z i u) y = _
      rw [iteratedDeriv_fun_sum (fun i _ => (hz i).contDiffAt)]
      exact Finset.sum_congr rfl (fun i _ => iteratedDeriv_const_mul_field (n := 2) (x := y) _ _)
    change (∑ i,X r i*∑ j,a i j t*X r j) ≤ ∫ y in (0:ℝ)..1,(1+M)/2*(F y)^2-(d t)⁻¹^4/2*(iteratedDeriv 2 F y)^2 at H
    rw [intervalIntegral.integral_sub (f := fun y => (1+M)/2*(F y)^2) (g := fun y => (d t)⁻¹^4/2*(iteratedDeriv 2 F y)^2) ((continuous_const.mul (hF.continuous.pow 2)).intervalIntegrable ..)
      ((continuous_const.mul ((hF.continuous_iteratedDeriv' 2).pow 2)).intervalIntegrable ..),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at H
    simp_rw [jets] at H
    rw [show (∫ y in (0:ℝ)..1,(F y)^2)=E r from
      orthogonal_section_mass b (fun i => (hb i).continuous) hGram (X r)] at H
    have he : θ r=t := projIcc_of_mem T.property hr
    change 2*(∑ i,X r i*∑ j,a i j (θ r)*X r j)+(d (θ r))⁻¹^4*(∫ y in (0:ℝ)..1,(V (θ r) y)^2) ≤ _
    rw [he]; linarith only [H]
  intro t
  have H := section_integrated_energy T.val (1+M) T.property E D G dE bound t.val t.property
  change _ ≤ E 0 at H
  dsimp only [E,G,G₀,V,θ,ContinuousMap.coe_mk] at H
  rw [h0] at H
  exact H

end KS.Stability