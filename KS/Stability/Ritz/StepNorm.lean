import KS.Stability.Ritz.BasisOrthonormal
open Set MeasureTheory Finset
namespace KS.Stability
/-- The measured squared norm of the actual step curvature is exactly
the Euclidean square of the vector passed to the three-channel matrix. -/
theorem shock_ritz_step_norm (N:ℕ) (u:ℕ→ℝ) {h:ℝ} (hp:0<h):
    let a:=fun k:ℕ=>(k:ℝ)*h
    let χ:=fun k:ℕ=>shockRitzBasis (a k) h
    let P:=fun x=>∑ i∈range N,u i*χ i x
    MemLp P 2 ritzHalfMeasure ∧ (∫ x,(P x)^2 ∂ritzHalfMeasure)=∑ i∈range N,(u i)^2:=by
  intro a χ P
  let μ:=ritzHalfMeasure
  have cm (i:ℕ):MemLp (χ i) 2 μ:=by
    dsimp only [χ,shockRitzBasis]
    apply (memLp_indicator_iff_restrict (μ:=μ) measurableSet_Ioc.nullMeasurableSet).mpr
    have cp : 0≤a i:=by dsimp only [a];positivity
    dsimp only [μ,ritzHalfMeasure];rw [Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (show Ioc (a i) (a i+h)⊆Ioi 0 from fun _ z=>cp.trans_lt z.1)]
    exact memLp_const _
  have pm:MemLp P 2 μ:=memLp_finsetSum _ (fun i _=>(cm i).const_mul _)
  let A:=fun i j (x:ℝ)=>(u i*u j)*(χ i x*χ j x)
  have I (i j:ℕ):Integrable (A i j) μ:=(memLp_one_iff_integrable.mp ((cm i).fun_mul (r:=1) (cm j))).const_mul _
  have point (x:ℝ):(P x)^2=∑ i∈range N,∑ j∈range N,A i j x:=by
    rw [sq];dsimp only [P];rw [Finset.sum_mul];apply sum_congr rfl;intro i _
    rw [Finset.mul_sum];apply sum_congr rfl;intro j _;dsimp only [A];ring
  have orth (i j:ℕ):(∫ x,A i j x ∂μ)=if i=j then (u i)^2 else 0:=by
    dsimp only [A];rw [integral_const_mul,shock_ritz_basis_orthonormal hp i j]
    split_ifs with h
    · subst j;ring
    · ring
  refine ⟨pm,?_⟩
  simp_rw [point]
  rw [integral_finsetSum (range N) (fun i _=>integrable_finsetSum (range N) (fun j _=>I i j))]
  apply sum_congr rfl;intro i hi
  rw [integral_finsetSum (range N) (fun j _=>I i j)];simp_rw [orth];simp [hi]
end KS.Stability