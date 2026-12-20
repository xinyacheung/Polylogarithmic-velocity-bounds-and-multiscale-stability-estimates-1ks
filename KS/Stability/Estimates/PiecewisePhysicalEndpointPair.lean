import KS.Stability.Estimates.PiecewisePhysicalDavies
import KS.Stability.PhysicalSpace.ActualMotherDaviesPair
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
private theorem observation_norm (L R : ℝ → ℝ) (o u κ t K : ℝ) (f : CellL2)
    (hf : ∀ᵐ y ∂cellMeasure,f y≠0 → κ*(L t+(R t-L t)*y-o-u*t)≤K) :
    ‖wallObservation L R o u κ t f‖≤Real.exp K*‖f‖ := by
  let A := κ*(L t-o-u*t)
  let B := κ*(R t-L t)
  have H := exp_support_norm B (K-A) f (hf.mono (by intro y hy hz; dsimp [A,B]; nlinarith only [hy hz]))
  change ‖Real.exp A • cellExp B f‖≤_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left H (Real.exp_pos _).le).trans_eq ?_
  rw [←mul_assoc,←Real.exp_add]
  ring_nf
theorem piecewise_physical_endpoint_pair {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {M : ℝ} {L R : ℝ → ℝ} {a b : ℝ} {S : WallOp} (flow : WallFlow φ hφ M L R a b S)
    (o u κ k F G : ℝ) (hk : 1≤k) (hκ : |κ|≤k) (ha : 0<a)
    (hw : ∀ t∈Icc a b,L t<R t)
    (hU : ∀ t∈Icc a b,∀ x∈Icc (L t) (R t), |physicalKSHeightSlope φ hφ t x-u|≤k^3)
    (f g : CellL2)
    (hf : ∀ᵐ y ∂cellMeasure,f y≠0 → κ*(L a+(R a-L a)*y-o-u*a)≤F)
    (hg : ∀ᵐ y ∂cellMeasure,g y≠0 → G≤κ*(L b+(R b-L b)*y-o-u*b)) :
    |inner ℝ (S f) g|≤Real.exp (129*k^4*(b-a)/2+F-G)*‖f‖*‖g‖ := by
  let E := 129*k^4*(b-a)/2
  have H := piecewise_physical_davies flow o u κ k hk hκ ha hw hU f
  have coef : Real.exp E^2=Real.exp (129*k^4*(b-a)) := by
    rw [pow_two,←Real.exp_add]; congr 1; dsimp [E]; ring
  have hnorm : ‖wallObservation L R o u κ b (S f)‖≤‖wallObservation L R o u κ a f‖*Real.exp E := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)).mp
    rwa [mul_pow,coef]
  have hi := observation_norm L R o u κ a F f hf
  have ho := observation_norm L R o u (-κ) b (-G) g (hg.mono (by intro y hy hz; nlinarith only [hy hz]))
  have pairing : inner ℝ (S f) g=inner ℝ (wallObservation L R o u κ b (S f))
      (wallObservation L R o u (-κ) b g) := by
    unfold wallObservation
    rw [real_inner_smul_left,real_inner_smul_right,←mul_assoc,←Real.exp_add]
    rw [show κ*(L b-o-u*b)+ -κ*(L b-o-u*b)=0 by ring,Real.exp_zero,one_mul,neg_mul]
    exact exp_cancel_pair _ _ _
  rw [pairing]
  apply (abs_real_inner_le_norm _ _).trans
  apply (mul_le_mul (hnorm.trans (mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le)) ho (norm_nonneg _) (by positivity)).trans_eq
  rw [sub_eq_add_neg,Real.exp_add,Real.exp_add]
  dsimp only [E]
  ring
end KS.Stability