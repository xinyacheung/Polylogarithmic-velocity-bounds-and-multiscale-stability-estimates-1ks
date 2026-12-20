import KS.Stability.Ritz.ModeLedgerFullFreeMargin
import KS.Stability.Ritz.ModeLedgerFullTest
import KS.Stability.Ritz.ModeLedgerPhysicalDifferential
import KS.Stability.Ritz.ModeLedgerParitySlots
import KS.Stability.Ritz.ModeLedgerTrueShift
import KS.Stability.Ritz.ModeLedgerShootingContinuum
open Set MeasureTheory Metric
namespace KS.Stability.RitzModeLedger
open ShotIntegerCertificate RitzFiniteFields

theorem shooting_full_line_free_margin {ε:ℝ} (ep:0≤ε) (small:ε≤1/10^19) :
    ∃ r : ℝ,99/100≤r ∧ r≤1 ∧ r^3+ε*r=1 ∧
    let z : ℂ := ⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    ∃ p∈closedBall centerP (1/10^10:ℝ),
    let G:=fun (j:ℕ) (x:ℝ)=>(∑' n,shockSpatialLayer ε z (shotArg p) j n x).re
    let q:=fun x=> -1+G 0 x
    let U:=shockExtend (-1) q
    let J1:=shockExtend 1 (G 1)
    let J2:=shockExtend (-1) (G 2)
    let J3:=shockExtend 1 (G 3)
    let J4:=shockExtend (-1) (G 4)
    let W:=fun x=>1-(3/20:ℝ)*(U x)^4
    let B:=fun x=>(3/10:ℝ)*iteratedDeriv 2 (fun y=>(U y)^4) x
    let A:=fun x=> -(3/40:ℝ)*iteratedDeriv 4 (fun y=>(U y)^4) x-(1/2:ℝ)*deriv U x+
      (3/40:ℝ)*deriv (fun y=>(U y)^5) x-(ε/4)*B x
    shotFull ε z 0 p=1 ∧ shotFull ε z 2 p=0 ∧ U 0=0 ∧ J2 0=0 ∧
    (∀ x,U (-x)= -U x ∧ HasDerivAt U (J1 x) x ∧ HasDerivAt J1 (J2 x) x ∧
      HasDerivAt J2 (J3 x) x ∧ HasDerivAt J3 (J4 x) x ∧ J4 x+ε*J2 x+U x*J1 x=0) ∧
    (∀ x,0≤x → |U x+1|≤6*Real.exp (-(1/3:ℝ)*x) ∧ |U (-x)-1|≤6*Real.exp (-(1/3:ℝ)*x)) ∧
    ∀ f : ℝ→ℝ,(∀ a b,AbsolutelyContinuousOnInterval f a b) →
      (∀ a b,AbsolutelyContinuousOnInterval (deriv f) a b) →
      MemLp (deriv (deriv f)) 2 volume →
      (1/1200000:ℝ)*((f 0)^2+(deriv f 0)^2+curvOn volume f)≤formOn volume W B A f := by
  obtain ⟨r,rl,ru,rt,p,hp,h0,h2,H⟩:=shooting_continuum ep small
  refine ⟨r,rl,ru,rt,?_⟩;intro z;refine ⟨p,hp,?_⟩;intro G q U J1 J2 J3 J4 W B A
  obtain ⟨zero,jzero,prof,far⟩:=qualified_profile ep small rl ru rt hp h0 h2
  refine ⟨h0,h2,zero,jzero,prof,far,?_⟩;intro f ac ad gi
  obtain ⟨_,_,ca,cb,iv,ij⟩:=qualified_moments ep small rl ru rt hp h0 h2
  have odd (x:ℝ):U (-x)= -U x:=(prof x).1
  have eq:=physical_slots_even ε U odd
  have we (x:ℝ):W (-x)=W x:=(eq x).1
  have be (x:ℝ):B (-x)=B x:=(eq x).2.1
  have ae (x:ℝ):A (-x)=A x:=(eq x).2.2
  have uc:Continuous U:=continuous_iff_continuousAt.mpr (fun x=>(prof x).2.1.continuousAt)
  have wm:Measurable W:=by dsimp only [W];fun_prop
  obtain ⟨M,_,hw,cap⟩:=actual_weight_extension ep small rl ru rt hp
  have capPos (x:ℝ) (hx:0≤x) : |W x|≤362:=by
    have same:W x=M x:=by dsimp only [W,U,shockExtend];rw [ite_eq_right (not_lt.mpr hx)];exact (hw x hx).symm
    rw [same];exact cap x
  have bound(x:ℝ):|W x|≤362:=by
    by_cases hx:0≤x
    · exact capPos x hx
    · rw [←we x];apply capPos;linarith
  obtain ⟨wi,bi,ai⟩:=full_test_integrability W B A f wm cb.measurable ca.measurable bound be ae ij iv ac ad gi
  apply full_line_free_margin W B A f wm cb.measurable ca.measurable we be ae ac ad gi wi bi ai
  intro Y odd diff parity hf hd hy
  let g:=deriv (deriv Y)
  let F:=fun (k j:ℕ) (x:ℝ)=>iteratedDeriv j (fun y=>(q y)^k) x
  let V:=fun x=> -(3/40)*F 4 4 x-F 1 1 x/2+(3/40)*F 5 1 x-(3/40)*ε*F 4 2 x
  let D:=fun x=>(3/10)*F 4 2 x
  let c:=shockRitzFreeScalar V D odd
  let s:=(∫ t,shockRitzFreeRow V D odd t*g t ∂ritzHalfMeasure)/c
  obtain ⟨cp,Q⟩:=H odd g (measurable_deriv _) hy
  refine ⟨c,s,cp,true_shift ep small rl ru rt hp g odd (measurable_deriv _) hy h0 h2 cp,?_⟩
  exact physical_square ep small rl ru rt hp Y odd diff parity hf hd hy h0 h2
    (lt_of_lt_of_le (by norm_num : (0:ℝ)<0.38) cp) Q

end KS.Stability.RitzModeLedger
