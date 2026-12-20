import KS.Stability.Clamped.MixedAssembly
import KS.Stability.Clamped.CombinationRep
import KS.Stability.Clamped.TestAdjoint
import KS.Stability.Clamped.WeakSections
open Set MeasureTheory
open scoped NNReal ContDiff
namespace KS.Stability
variable {T : ℝ≥0}

noncomputable def pulledAdjoint (l d v e : ℝ) (U g : ℝ → ℝ) (y : ℝ) : ℝ :=
  -d⁻¹^4*iteratedDeriv 4 g y-d⁻¹^2*iteratedDeriv 2 g y-
    ((v+e*y-U (l+d*y))/d)*deriv g y+(deriv U (l+d*y)-e/(2*d))*g y

set_option maxHeartbeats 850000 in
theorem section_weak_equation (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (hs : 0 < s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0 < d t)
    (v e : ℝ) (P : PhysicalSection T)
    (ode : SectionSolves P d hd (pulledPhysicalSlope φ hφ s hs l d) v e)
    (x : CellL2) (g : ℝ → ℝ) (hg : ClampedRep x g) (hg4 : ContDiff ℝ 4 g)
    (w : Fin P.n → ℝ) (hw : x=∑ i,w i • P.z i) (t : TimeInterval T) :
    HasDerivAt (fun r => inner ℝ (P.path r) x)
      (∫ y in (0:ℝ)..1,(∑ i,P.X t.val i*P.b i y)*
        pulledAdjoint (l t) (d t) v e (physicalKSHeightSlope φ hφ (s+t.val)) g y) t.val := by
  let c := P.X t.val
  let U := pulledPhysicalSlope φ hφ s hs l d
  let A := fun i j => clampedEntry d hd U v e (P.b j) (P.b i) (P.rep j).1 (P.rep i).1
  let B := fun y => (v+e*y-U (t,y))/d t
  let k := (d t)⁻¹^2
  let F := fun (q : Fin P.n → ℝ) y => ∑ i,q i*P.b i y
  let p := fun i j y => -k^2*iteratedDeriv 2 (P.b j) y*iteratedDeriv 2 (P.b i) y +
    k*deriv (P.b j) y*deriv (P.b i) y + (B y*deriv (P.b j) y+e/(2*d t)*P.b j y)*P.b i y
  have he (r : ℝ) : inner ℝ (P.path r) x=∑ i,w i*P.X r i := by
    rw [hw]; simp only [inner_sum,real_inner_smul_right]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun z : ℝ => w i*z) (P.ortho.inner_left_fintype (P.X r) i)
  simp_rw [he]
  have DH : HasDerivAt (fun r => ∑ i,w i*P.X r i) (∑ i,w i*∑ j,A i j t*c j) t.val :=
    HasDerivAt.fun_sum (fun i _ => (ode t i).const_mul (w i))
  have hk : k^2=(d t)⁻¹^4 := by dsimp [k]; ring
  have hp (i j) : Continuous (p i j) := by
    have H (i : Fin P.n) := (P.rep i).1.continuous_iteratedDeriv' 2
    have D (i : Fin P.n) := (P.rep i).1.continuous_deriv (by decide)
    have C (i : Fin P.n) := (P.rep i).1.continuous
    have hB : Continuous B := ((continuous_const.add (continuous_const.mul continuous_id)).sub
      (U.continuous.comp (continuous_const.prodMk continuous_id))).div_const _
    dsimp only [p]; fun_prop
  have hA (i j) : A i j t = ∫ y in (0:ℝ)..1,p i j y := by
    dsimp only [A,clampedEntry,ContinuousMap.coe_mk,p]; rw [hk]
  have Fw := section_combination_rep P.z P.b P.rep w
  rw [← hw] at Fw
  have Fc := section_combination_rep P.z P.b P.rep c
  have hU := (physicalKSHeightSlope_space_contDiff_four φ hφ (add_pos_of_pos_of_nonneg hs t.property.1)).of_le (show (1:ℕ∞ω) ≤ 4 by decide)
  have HI := clamped_test_adjoint (l t) (d t) v e (hd t) _ (F c) g hU Fc.1 hg4
    Fc.2.1 Fc.2.2.1 Fc.2.2.2.1 Fc.2.2.2.2.1
  have jets (q : Fin P.n → ℝ) (m : ℕ) (hm : m ≤ 2) (y : ℝ) :
      iteratedDeriv m (F q) y=∑ i,q i*iteratedDeriv m (P.b i) y := by
    let z := fun i y => q i*P.b i y
    have hz i : ContDiff ℝ m (z i) := contDiff_const.mul ((P.rep i).1.of_le (by exact_mod_cast hm))
    change iteratedDeriv m (fun u => ∑ i,z i u) y = _
    rw [iteratedDeriv_fun_sum (fun i _ => (hz i).contDiffAt)]
    exact Finset.sum_congr rfl (fun i _ => iteratedDeriv_const_mul_field (n := m) (x := y) _ _)
  convert DH using 1
  symm
  simp_rw [hA]
  rw [clamped_mixed_double_sum w c p hp]
  refine Eq.trans (intervalIntegral.integral_congr_Ioo_of_le (by norm_num) (fun y hy => ?_)) HI
  have hj m := cell_jet_identity Fw hg m y hy
  have h0 : F w y=g y := by simpa using hj 0
  have h1 : deriv (F w) y=deriv g y := by simpa using hj 1
  have d1 q : deriv (F q) y=∑ i,q i*deriv (P.b i) y := by simpa using jets q 1 (by decide) y
  change _ = -(d t)⁻¹^4*iteratedDeriv 2 (F c) y*iteratedDeriv 2 g y+
    k*deriv (F c) y*deriv g y+(B y*deriv (F c) y+e/(2*d t)*F c y)*g y
  rw [← hk,← hj 2,← h0,← h1,jets c 2 (by decide),jets w 2 (by decide),d1 c,d1 w]
  exact clamped_mixed_density k (B y) (e/(2*d t)) w c (fun i => P.b i y)
    (fun i => deriv (P.b i) y) (fun i => iteratedDeriv 2 (P.b i) y)

end KS.Stability