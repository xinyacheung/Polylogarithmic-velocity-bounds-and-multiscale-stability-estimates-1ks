import KS.Stability.Ritz.ResidualAtArgument
import KS.Stability.Ritz.ReflectedSlots
import KS.Stability.Ritz.SchurTruncation
import KS.Stability.Ritz.TruncationIntegrability
open Set MeasureTheory Finset Complex Metric Filter
namespace KS.Stability.ShotIntegerCertificate
private theorem mode_cont (l:List RitzMode) (j:ℕ) : Continuous (fun x:ℝ=>RitzMode.value l x j):=by
  induction l with
  | nil=>simp [RitzMode.value,continuous_const]
  | cons a t ih=>
    change Continuous (fun x:ℝ=>a.eval x j+RitzMode.value t x j)
    apply Continuous.add _ ih;dsimp only [RitzMode.eval];fun_prop
/-- The measured Schur loss from omitting orders 33 onward on the selected
physical root, for all continuous curvature tests in both parity sectors.
Only the retained L² rank row and its scalar lower certificate remain. -/
theorem actual_shooting_schur_truncation {ε:ℝ} (ep:0≤ε) (small:ε≤1/10^19) :
    ∃ r : ℝ,99/100≤r ∧ r≤1 ∧ r^3+ε*r=1 ∧
    let z:ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    ∃ p∈closedBall centerP (1/10^10:ℝ),
    let l:=ritzTrueLayer ε z (shotArg p)
    let P:=fun (k:ℕ) (y:ℝ)=>(-1+(∑' n,shockSpatialLayer ε z (shotArg p) 0 n y).re)^k
    let F:=fun (p j:ℕ) (x:ℝ)=>iteratedDeriv j (P p) x
    let S:=fun (p j:ℕ) (x:ℝ)=>(∑ n∈range 33,RitzMode.value (RitzMode.powerLayer l p n) x j).re
    let V:=fun (f:ℕ→ℕ→ℝ→ℝ) x=> -(3/40)*f 4 4 x-f 1 1 x/2+(3/40)*f 5 1 x-(3/40)*ε*f 4 2 x
    let D:=fun (f:ℕ→ℕ→ℝ→ℝ) x=>(3/10)*f 4 2 x
    let _v:=fun x=>V F x-V S x
    let _d:=fun x=>D F x-D S x
    let μ:=ritzHalfMeasure
    (∑' n,shockSpatialLayer ε z (shotArg p) 0 n 0).re=1 ∧
    (∑' n,shockSpatialLayer ε z (shotArg p) 2 n 0).re=0 ∧
    ∀ (g:ℝ→ℝ) (odd:Bool) (cmin:ℝ), Measurable g → MemLp g 2 μ → 0<cmin →
    let b:=shockRitzFreeRow (V S) (D S) odd
    let bn:=Real.sqrt (∫ s,(b s)^2 ∂μ)
    let c0:=shockRitzFreeScalar (V S) (D S) odd
    let e:ℝ:=16/10^12
    let R:=fun x=>∫ s,ritzRamp x s*g s ∂μ
    let G:=fun x=>∫ s,ritzStep x s*g s ∂μ
    let H:=fun (A B:ℝ→ℝ)=>(∫ x,A x*(R x)^2 ∂μ)+(∫ x,B x*(G x)^2 ∂μ)-
      (∫ s,shockRitzFreeRow A B odd s*g s ∂μ)^2/shockRitzFreeScalar A B odd
    MemLp b 2 μ → cmin+e≤c0 → cmin≤shockRitzFreeScalar (V F) (D F) odd ∧
      |H (V F) (D F)-H (V S) (D S)|≤(11/10^15+e*(2*bn+e)/cmin+bn^2*e/(cmin*c0))*(∫ s,(g s)^2 ∂μ):=by
  obtain ⟨r,rl,ru,rt,p,hp,M⟩:=actual_shooting_corrected_ritz_moments ep small
  refine ⟨r,rl,ru,rt,?_⟩;intro z;refine ⟨p,hp,?_⟩
  intro l P F S V D v d μ
  have m0:=M.1
  change shockExtend (-1) (fun x=> -1+(∑' n,shockSpatialLayer ε z (shotArg p) 0 n x).re) 0=0 at m0
  simp only [shockExtend,lt_self_iff_false,ite_false] at m0
  refine ⟨by linarith only [m0],M.2.1,?_⟩
  intro g odd cmin gm gi cp b bn c0 e R G H bi cpay
  let q:=fun y:ℝ=> -1+(∑' n,shockSpatialLayer ε z (shotArg p) 0 n y).re
  let U:=shockExtend (-1) q
  let dPhys:=fun x=>(3/10:ℝ)*iteratedDeriv 2 (fun y=>(U y)^4) x
  let vPhys:=fun x=> -(3/40:ℝ)*iteratedDeriv 4 (fun y=>(U y)^4) x-(1/2:ℝ)*deriv U x+
    (3/40:ℝ)*deriv (fun y=>(U y)^5) x-(ε/4)*dPhys x
  obtain ⟨_,_,cv,cd,tv,td⟩:=M
  have eq (x:ℝ) (hx:0<x):vPhys x=V F x ∧ dPhys x=D F x:=shock_ritz_reflected_slots q ε hx
  have vm:Measurable (V F):=by
    have m (p j:ℕ):Measurable (F p (j+1)):=by dsimp only [F];rw [iteratedDeriv_succ];exact measurable_deriv _
    have f44:=m 4 3;have f11:=m 1 0;have f51:=m 5 0;have f42:=m 4 1
    dsimp only [V];fun_prop (disch:=first | exact f44 | exact f11 | exact f51 | exact f42)
  have dm:Measurable (D F):=by dsimp only [D,F];apply Measurable.const_mul;rw [show 2=1+1 by decide,iteratedDeriv_succ];exact measurable_deriv _
  have cs (p j:ℕ):Continuous (S p j):=by apply Complex.continuous_re.comp;exact continuous_finsetSum _ (fun n _=>mode_cont _ j)
  have cw:Continuous (V S):=by dsimp only [V];fun_prop (disch:=apply cs)
  have cj:Continuous (D S):=by dsimp only [D];fun_prop (disch:=apply cs)
  obtain ⟨vme,dme,mom⟩:=ritz_residual_at_argument ep small rl ru rt p hp
  have tV : IntegrableOn (fun x=>|V F x| *(1+x)^3) (Ioi 0):=by
    apply (show IntegrableOn (fun x=>|vPhys x| *(1+x)^3) (Set.Ioi 0) volume from tv).congr_fun _ measurableSet_Ioi
    intro x hx;exact congrArg (fun y:ℝ=>|y| *(1+x)^3) (eq x hx).1
  have tD : IntegrableOn (fun x=>|D F x| *(1+x)) (Ioi 0):=by
    apply (show IntegrableOn (fun x=>|dPhys x| *(1+x)) (Set.Ioi 0) volume from td).congr_fun _ measurableSet_Ioi
    intro x hx;exact congrArg (fun y:ℝ=>|y| *(1+x)) (eq x hx).2
  obtain ⟨vp,wp,di,ji,iw,ij⟩:=shock_ritz_truncation_integrability (V F) (D F) (V S) (D S) vm dm cw.measurable cj.measurable tV tD
    (fun j _=>(mom j).1) (fun j _=>(mom j).2.2.1)
  have loc (x:ℝ) (xp:0≤x):IntervalIntegrable g volume 0 x:=by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le xp).mpr
    have I:=gi.mono_measure (Measure.restrict_mono_set (μ:=volume) (show Ioc (0:ℝ) x⊆Ioi 0 from fun _ z=>z.1))
    exact I.integrable (by norm_num)
  obtain ⟨sc,ri,rpay,vi,dj,qpay⟩:=shock_ritz_residual_functionals v d g odd vme dme gm gi loc mom
  exact shock_ritz_schur_truncation (V F) (D F) (V S) (D S) g odd cw.measurable cj.measurable gm gi loc vp wp di ji iw ij bi cp cpay sc ri rpay vi dj qpay
end KS.Stability.ShotIntegerCertificate
