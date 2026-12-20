import KS.Stability.Ritz.FreeTraceCoefficients
open Set MeasureTheory
namespace KS.Stability
noncomputable def shockRitzFreeRow (V D:ℝ→ℝ) (odd:Bool) (s:ℝ):ℝ:=
  (∫ x in Ici s,V x*x^(if odd then 1 else 0:ℕ)*(x-s))+(if odd then ∫ x in Ici s,D x else 0)
noncomputable def shockRitzFreeScalar (V D:ℝ→ℝ) (odd:Bool):ℝ:=
  (∫ x in Ioi (0:ℝ),V x*x^(2*(if odd then 1 else 0:ℕ)))+(if odd then ∫ x in Ioi (0:ℝ),D x else 0)
private theorem rank_weight_integrable (v:ℝ→ℝ) (s:ℝ) (sp:0<s) (i:ℕ) (d0:IntegrableOn (fun x=>v x*x^i) (Ioi 0))
    (d1:IntegrableOn (fun x=>v x*x^(i+1)) (Ioi 0)) :
    IntegrableOn (fun x=>v x*x^i*(x-s)) (Ici s):=by
  have H:=d1.sub (d0.mul_const s)
  apply (H.mono_set (show Ici s⊆Ioi 0 from fun _ h=>sp.trans_le h)).congr_fun _ measurableSet_Ici
  intro x _;dsimp only [Pi.sub_apply];rw [pow_succ];ring
/-- The measured rank row and scalar are linear in the two slots, with
all integral subtractions justified on the actual positive half line. -/
theorem shock_ritz_rank_linear (V D W E:ℝ→ℝ) (odd:Bool)
    (vp:∀ j≤2,IntegrableOn (fun x=>V x*x^j) (Ioi 0)) (wp:∀ j≤2,IntegrableOn (fun x=>W x*x^j) (Ioi 0))
    (di:IntegrableOn D (Ioi 0)) (ei:IntegrableOn E (Ioi 0)) :
    (∀ s>0,shockRitzFreeRow (fun x=>V x-W x) (fun x=>D x-E x) odd s=
      shockRitzFreeRow V D odd s-shockRitzFreeRow W E odd s) ∧
    shockRitzFreeScalar (fun x=>V x-W x) (fun x=>D x-E x) odd=
      shockRitzFreeScalar V D odd-shockRitzFreeScalar W E odd:=by
  let j:ℕ:=if odd then 1 else 0
  have j1 : j≤1:=by cases odd <;> decide
  have j2 : 2*j≤2:=by omega
  constructor
  · intro s sp;have box : Ici s⊆Ioi 0:=fun _ h=>sp.trans_le h
    have vi:=rank_weight_integrable V s sp j (vp j (by omega)) (vp _ (by omega))
    have wi:=rank_weight_integrable W s sp j (wp j (by omega)) (wp _ (by omega))
    dsimp only [shockRitzFreeRow];change (∫ x in Ici s,(V x-W x)*x^j*(x-s))+_=_
    simp_rw [sub_mul]
    rw [integral_sub vi wi]
    dsimp only [j]
    cases odd <;> simp only [ite_false,ite_true,Bool.false_eq_true,add_zero,integral_sub (di.mono_set box) (ei.mono_set box)]; ring
  · dsimp only [shockRitzFreeScalar];change (∫ x in Ioi (0:ℝ),(V x-W x)*x^(2*j))+_=_
    simp_rw [sub_mul];rw [integral_sub (vp _ j2) (wp _ j2)]
    dsimp only [j]
    cases odd <;> simp only [ite_false,ite_true,Bool.false_eq_true,add_zero,integral_sub di ei]; ring
end KS.Stability
