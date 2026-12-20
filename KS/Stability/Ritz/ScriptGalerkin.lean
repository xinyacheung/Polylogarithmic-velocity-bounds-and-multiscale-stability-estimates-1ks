import KS.Stability.Ritz.ScriptEntries
import KS.Stability.Ritz.BasisIntegrability
open Set MeasureTheory Finset
namespace KS.Stability
/-- The measured Schur form on an arbitrary step vector is precisely
the finite matrix from the three local moments and the normalized free
row. The nominal numeric certificate can be applied to this vector. -/
theorem shock_ritz_script_galerkin (T0 T1 b:ℝ→ℝ) (t0:Continuous T0) (t1:Continuous T1) (bc:Continuous b)
    (N:ℕ) (u:ℕ→ℝ) {h:ℝ} (hp:0<h) (c:ℝ) :
    let a:=fun k:ℕ=>(k:ℝ)*h
    let χ:=fun k:ℕ=>shockRitzBasis (a k) h
    let X:=fun k:ℕ=>∫ x in (0:ℝ)..h,T0 (a k+x)+x*T1 (a k+x)
    let Y:=fun k:ℕ=>∫ x in (0:ℝ)..h,T1 (a k+x)
    let Z:=fun k:ℕ=>(2/h)*(∫ x in (0:ℝ)..h,x*T0 (a k+x))+(1/h)*(∫ x in (0:ℝ)..h,x^2*T1 (a k+x))
    let off:=fun l r:ℕ=>X r+(a r-(a l+h/2))*Y r
    let M:=fun i j:ℕ=>if i < j then off i j else if j < i then off j i else Z i
    let d:=fun i:ℕ=>(∫ x in (0:ℝ)..h,b (a i+x))/Real.sqrt h
    let P:=fun x=>∑ i∈range N,u i*χ i x
    let μ:=ritzHalfMeasure
    (∫ z:ℝ×ℝ,shockRitzKernel T0 T1 z.1 z.2*P z.1*P z.2 ∂μ.prod μ)-(∫ x,b x*P x ∂μ)^2/c=
      (∑ i∈range N,∑ j∈range N,u i*u j*M i j)-(∑ i∈range N,u i*d i)^2/c:=by
  intro a χ X Y Z off M d P μ
  let K:=fun z:ℝ×ℝ=>shockRitzKernel T0 T1 z.1 z.2
  let A:=fun i j (z:ℝ×ℝ)=>K z*χ i z.1*χ j z.2
  let B:=fun i x=>b x*χ i x
  have ap (i:ℕ):0≤a i:=by dsimp only [a];positivity
  have kc : Continuous K:=shock_ritz_kernel_continuous T0 T1 t0 t1
  have ints (i j:ℕ):Integrable (A i j) (μ.prod μ) ∧ Integrable (B i) μ:=
    shock_ritz_basis_integrability K b kc bc (ap i) (ap j)
  have entries (i j:ℕ):(∫ z,A i j z ∂μ.prod μ)=M i j ∧ (∫ x,B i x ∂μ)=d i:=
    shock_ritz_script_entries T0 T1 b t0 t1 hp i j
  have weighted (i j:ℕ):Integrable (fun z=>(u i*u j)*A i j z) (μ.prod μ):=(ints i j).1.const_mul _
  have wr (i:ℕ):Integrable (fun x=>u i*B i x) μ:=(ints i i).2.const_mul _
  have eq (z:ℝ×ℝ):K z*P z.1*P z.2=∑ i∈range N,∑ j∈range N,(u i*u j)*A i j z:=by
    dsimp only [P];rw [Finset.mul_sum (s := range N) (f := fun i => u i * χ i z.1),Finset.sum_mul];apply Finset.sum_congr rfl;intro i _
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;dsimp only [A];ring
  have eqr (x:ℝ):b x*P x=∑ i∈range N,u i*B i x:=by
    dsimp only [P];rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;dsimp only [B];ring
  change (∫ z,K z*P z.1*P z.2 ∂μ.prod μ)-_=_
  simp_rw [eq,eqr]
  rw [integral_finsetSum (range N) (fun i _=>integrable_finsetSum (range N) (fun j _=>weighted i j)),
      integral_finsetSum (range N) (fun i _=>wr i)]
  have split (i:ℕ): (∫ z,∑ j∈range N,(u i*u j)*A i j z ∂μ.prod μ)=∑ j∈range N,u i*u j*M i j:=by
    rw [integral_finsetSum (range N) (fun j _=>weighted i j)]
    apply Finset.sum_congr rfl;intro j _;rw [integral_const_mul,(entries i j).1]
  simp_rw [split,integral_const_mul]
  simp_rw [fun i => (entries i i).2]

end KS.Stability