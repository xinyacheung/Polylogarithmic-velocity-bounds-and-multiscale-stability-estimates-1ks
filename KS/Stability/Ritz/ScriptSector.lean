import KS.Stability.Ritz.ActualSector
import KS.Stability.Ritz.ActualSectorIntegrability
import KS.Stability.Ritz.FullKernelIdentity
open Set MeasureTheory Filter
namespace KS.Stability
/-- The actual half-line H² differential form against a real even or odd
test is exactly the continuous Schur kernel from the quartic Ritz script,
before step projection, tail truncation, or any finite calculation. -/
theorem shock_ritz_script_sector (w V D f : ℝ→ℝ) (odd : Bool)
    (diff : DifferentiableAt ℝ f 0) (parity : ∀ t,f (-t)=(if odd then -f t else f t))
    (hf : ∀ x≥0,AbsolutelyContinuousOnInterval f 0 x)
    (hd : ∀ x≥0,AbsolutelyContinuousOnInterval (deriv f) 0 x)
    (vm : Measurable V) (dm : Measurable D)
    (iv : IntegrableOn (fun x=>|V x| *(1+x)^3) (Ioi 0))
    (iD : IntegrableOn (fun x=>|D x| *(1+x)) (Ioi 0)) :
    let μ:=ritzHalfMeasure
    let j : ℕ:=if odd then 1 else 0
    let c:=(∫ x in Ioi (0:ℝ),V x*x^(2*j))+(if odd then ∫ x in Ioi (0:ℝ),D x else 0)
    let b:=fun t=>(∫ x in Ici t,V x*x^j*(x-t))+(if odd then ∫ x in Ici t,D x else 0)
    let T0:=fun v=>(∫ x in Ici v,V x*(x-v)^2)+∫ x in Ici v,D x
    let T1:=fun v=>∫ x in Ici v,V x*(x-v)
    let g:=deriv (deriv f)
    let a:=if odd then deriv f 0 else f 0
    let B:=∫ p:ℝ×ℝ,shockRitzKernel T0 T1 p.1 p.2*g p.1*g p.2 ∂μ.prod μ
    let β:=∫ s,b s*g s ∂μ
    IntegrableOn (fun s=>(g s)^2) (Ioi 0) → 0<c →
    (∫ x,w x*(g x)^2 ∂μ)+(∫ x,D x*(deriv f x)^2 ∂μ)+(∫ x,V x*(f x)^2 ∂μ)=
      (∫ x,w x*(g x)^2 ∂μ)+(B-β^2/c)+c*(a+β/c)^2 := by
  intro μ j c b T0 T1 g a B β gi cp
  let e:=fun x : ℝ=>if odd then x else 1
  let d:=fun _:ℝ=>if odd then (1:ℝ) else 0
  let R:=fun (A E : ℝ→ℝ) (K:ℝ→ℝ→ℝ) s=>(∫ x,A x*E x*K x s ∂μ)*g s
  let H:=fun (A : ℝ→ℝ) (K:ℝ→ℝ→ℝ) (p:ℝ×ℝ)=>(∫ x,A x*K x p.1*K x p.2 ∂μ)*g p.1*g p.2
  obtain ⟨⟨ri,hi⟩,⟨rj,hj⟩⟩:=shock_ritz_actual_sector_integrability w V D f odd diff parity hf hd vm dm iv iD gi
  have good : ∀ᵐ s ∂μ,0<s:=ae_restrict_mem measurableSet_Ioi
  have pos : ∀ᵐ p:ℝ×ℝ ∂μ.prod μ,0<p.1 ∧ 0<p.2:=by
    apply (Measure.ae_prod_iff_ae_ae ((measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const measurable_snd))).mpr
    filter_upwards [good] with s hs;filter_upwards [good] with t ht;exact ⟨hs,ht⟩
  have re (x : ℝ) : e x=x^j:=by cases odd <;> simp [e,j]
  have cval : (∫ x,V x*(e x)^2 ∂μ)+(∫ x,D x*(d x)^2 ∂μ)=c:=by
    simp_rw [re]
    exact (shock_ritz_free_trace_coefficients V D odd (s:=1) zero_lt_one).2
  have r : (∫ x,R V e ritzRamp x ∂μ)+(∫ x,R D d ritzStep x ∂μ)=β:=by
    rw [←integral_add ri rj]
    apply integral_congr_ae;filter_upwards [good] with s hs
    change (∫ x,V x*e x*ritzRamp x s ∂μ)*g s+(∫ x,D x*d x*ritzStep x s ∂μ)*g s=b s*g s
    rw [←add_mul];congr 1;simp_rw [re]
    exact (shock_ritz_free_trace_coefficients V D odd hs).1
  have hz : (∫ x,H V ritzRamp x ∂μ.prod μ)+(∫ x,H D ritzStep x ∂μ.prod μ)=B:=by
    rw [←integral_add hi hj]
    apply integral_congr_ae;filter_upwards [pos] with p hp
    change (∫ x,V x*ritzRamp x p.1*ritzRamp x p.2 ∂μ)*g p.1*g p.2+(∫ x,D x*ritzStep x p.1*ritzStep x p.2 ∂μ)*g p.1*g p.2=_
    rw [←add_mul,←add_mul,shock_ritz_full_kernel_identity V D vm iv hp.1 hp.2]
  have orig:=shock_ritz_actual_sector w V D f odd diff parity hf hd vm dm iv iD gi (cp.trans_le cval.ge)
  change _=(∫ x,w x*(g x)^2 ∂μ)+((∫ x,H V ritzRamp x ∂μ.prod μ)+(∫ x,H D ritzStep x ∂μ.prod μ)-_)+_ at orig
  rw [←cval,←r,←hz]
  exact orig
end KS.Stability