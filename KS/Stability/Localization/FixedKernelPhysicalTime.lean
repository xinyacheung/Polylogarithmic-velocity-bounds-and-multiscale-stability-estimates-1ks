import KS.Stability.Localization.FixedKernelSlice
import KS.Stability.Localization.MassTestBalance
import KS.Stability.Localization.DissipationPhysical
open Set MeasureTheory SchwartzMap Filter
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Time-Lipschitz bound for the fixed spatial smoothing of the actual hyperbolic solution on a finite positive-time rectangle. -/
theorem local_fixed_kernel_physical_time (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch x₀ r L a b : ℝ) (lp : 0<L) (ab : a≤b)
    (pos : ∀ s∈Icc a b,0<epoch+r^4*(L*s))
    (k : ℕ → ℝ → ℝ) (D M : ℝ) (hd : 0≤D)
    (ck : ∀ i≤4,Continuous (k i)) (bound : ∀ i≤4,∀ y∈Icc (-1:ℝ) 1, |k i y|≤D)
    (dk : ∀ i<4,∀ y∈Icc (-1:ℝ) 1,HasDerivAt (k i) (k (i+1) y) y)
    (walls : ∀ i<4,k i (-1)=0 ∧ k i 1=0) :
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let ν := (L^3)⁻¹
    let η := r^2/L
    |ν|≤1 → |η|≤1 → (∀ t∈Icc a b,(∫ y in (-1:ℝ)..1,(U t y)^2)≤M) →
    |∫ y in (-1:ℝ)..1,k 0 y*U b y-k 0 y*U a y|≤(b-a)*(3*D*(2+M)) := by
  intro U ν η nv ep mass
  let V := fun i : ℕ => fun t : ℝ => iteratedDeriv i (U t)
  have cj (i : ℕ) (hi : i≤4) : ContinuousOn (Function.uncurry (V i)) (Icc a b ×ˢ Icc (-1:ℝ) 1) :=
    (finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀) (l:=(-1:ℝ)) (h:=1) pos i hi).congr (fun z _ => by cases z; rfl)
  have dx (i : ℕ) (hi : i<4) (t : ℝ) (ht : t∈Icc a b) (y : ℝ) (_ : y∈Icc (-1:ℝ) 1) :
      HasDerivAt (V i t) (V (i+1) t y) y := by
    have hc := finiteProtectedHLSlowVelocity_space_smooth φ hφ (p:=p) (x₀:=x₀) (pos t ht)
    simpa only [V,iteratedDeriv_succ] using (hc.differentiable_iteratedDeriv i (by exact_mod_cast hi) y).hasDerivAt
  have dt (t : ℝ) (ht : t∈Icc a b) (y : ℝ) (_ : y∈Icc (-1:ℝ) 1) :
      HasDerivAt (fun z => V 0 z y) (-(ν*V 4 t y)-η*V 2 t y-V 0 t y*V 1 t y) t := by
    simpa only [V,ν,η,iteratedDeriv_zero,iteratedDeriv_one,neg_mul] using
      hasDerivAt_finiteProtectedHLSlowVelocity_PDE φ hφ (p:=p) (x₀:=x₀) lp (pos t ht) y
  let K := fun (i : ℕ) (_ : ℝ) => k i
  have H := local_mass_test_balance V K (fun _ _ => 0) ν η a b ab
    (fun i hi => ((ck i hi).comp (continuous_snd (X:=ℝ))).continuousOn)
    continuousOn_const (fun i hi _ _ y hy => dk i hi y hy)
    (fun _ _ _ _ => hasDerivAt_const _ _) (fun i hi _ _ => walls i hi) cj dx dt
  simp only [V,iteratedDeriv_zero,K,zero_mul,add_zero] at H
  rw [H]
  let g := fun t => ∫ y in (-1:ℝ)..1,-(ν*k 4 y+η*k 2 y)*U t y+k 1 y*(U t y)^2/2
  have loc (t : ℝ) (ht : t∈Icc a b) : |g t|≤3*D*(2+M) := by
    have hc := finiteProtectedHLSlowVelocity_space_smooth φ hφ (p:=p) (x₀:=x₀) (pos t ht)
    apply local_fixed_kernel_slice (U t) _ _ _ ν η D M nv ep hd
      ((hc.continuous.pow 2).intervalIntegrable _ _)
      (fun y hy => ⟨bound 1 (by decide) y hy,bound 2 (by decide) y hy,bound 4 (by decide) y hy⟩) (mass t ht)
  have pay := intervalIntegral.norm_integral_le_of_norm_le_const (f:=g) (a:=a) (b:=b) (C:=3*D*(2+M))
    (fun t ht => by simpa only [Real.norm_eq_abs] using loc t ((uIoc_of_le ab ▸ ht : t∈Ioc a b) |> fun h => ⟨h.1.le,h.2⟩))
  change |∫ t in a..b,g t|≤(b-a)*(3*D*(2+M))
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ab),mul_comm] using pay

end KS.Stability

