import KS.Stability.Ritz.FiniteMomentOutput
import KS.Stability.Ritz.FiniteMoments
open Complex MeasureTheory Finset
namespace KS.Stability
namespace RitzFiniteFields

noncomputable def total (f : (n:ℕ) → Fin (n+1) → ℝ) : ℝ :=
  ∑ n∈range 33, ∑ k, f n k

noncomputable def channel (L:ℝ) (T Y W:ℝ→ℝ) : Fin 4 → ℝ :=
  ![∫ t:ℝ in 0..(1/128:ℝ), T (L+t)+t*Y (L+t),
    ∫ t:ℝ in 0..(1/128:ℝ), Y (L+t),
    256*(∫ t:ℝ in 0..(1/128:ℝ),t*T (L+t))+128*(∫ t:ℝ in 0..(1/128:ℝ),t^2*Y (L+t)),
    W (L+1/256)]

private theorem total_integral (f : (n:ℕ) → Fin (n+1) → ℝ → ℝ)
    (fc:∀ n k,Continuous (f n k)) :
    total (fun n k=>∫ t:ℝ in 0..(1/128:ℝ), f n k t)=
    ∫ t:ℝ in 0..(1/128:ℝ), total (fun n k=>f n k t) := by
  unfold total
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl;intro n _
    rw [intervalIntegral.integral_finsetSum]
    intro k _;exact (fc n k).intervalIntegrable ..
  · intro n _;apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ (fun k _=>fc n k)

theorem total_channel (L:ℝ) (T Y W : (n:ℕ)→Fin (n+1)→ℝ→ℝ)
    (tc:∀ n k, Continuous (T n k)) (yc:∀ n k, Continuous (Y n k)) (j:Fin 4) :
    total (fun n k=>channel L (T n k) (Y n k) (W n k) j)=
    channel L (fun x=>total (fun n k=>T n k x)) (fun x=>total (fun n k=>Y n k x))
      (fun x=>total (fun n k=>W n k x)) j := by
  fin_cases j
  · change total (fun n k=>∫ t:ℝ in 0..(1/128:ℝ),T n k (L+t)+t*Y n k (L+t))=_
    rw [total_integral _ (fun n k=>by fun_prop (disch:=first | apply tc | apply yc))]
    simp only [channel,total,sum_add_distrib,mul_sum]
    rfl
  · exact total_integral _ (fun n k=>(yc n k).comp (continuous_const.add continuous_id))
  · change total (fun n k=>256*(∫ t:ℝ in 0..(1/128:ℝ),t*T n k (L+t))+
                            128*(∫ t:ℝ in 0..(1/128:ℝ),t^2*Y n k (L+t)))=_
    have split (f g : (n:ℕ)→Fin (n+1)→ℝ) : total (fun n k=>256*f n k +128*g n k)=256*total f+128*total g := by
      simp only [total,mul_sum,sum_add_distrib]
    rw [split,total_integral _ (fun n k=>by fun_prop (disch:=apply tc)),
      total_integral _ (fun n k=>by fun_prop (disch:=apply yc))]
    change 256*_+128*_=256*_+128*_
    simp only [total,mul_sum]
  · rfl

noncomputable def mode (z:ℂ) (A:RitzCoeffs) (n k:ℕ) (x:ℝ) :=
  (A n k*Complex.exp (-ritzRate z n k*x)).re
noncomputable def t0 (ε:ℝ) (z ζ:ℂ) (n k:ℕ) : ℂ :=
  2*(ritzPotentialModes ε z ζ n k/ritzRate z n k^3)+ritzSecondModes ε z ζ n k/ritzRate z n k
noncomputable def t1 (ε:ℝ) (z ζ:ℂ) (n k:ℕ) : ℂ :=
  ritzPotentialModes ε z ζ n k/ritzRate z n k^2
noncomputable def wt (ε:ℝ) (z ζ:ℂ) (n k:ℕ) : ℂ :=
  (if n=0 then 1 else 0)-(3/20:ℂ)*ritzBinPower (ritzSeriesEntry ε z ζ) 4 n k

private theorem integral_real (f:ℝ→ℂ) (fc:Continuous f) :
    (∫ t:ℝ in 0..(1/128:ℝ),f t).re=∫ t:ℝ in 0..(1/128:ℝ),(f t).re :=
  (intervalIntegral.intervalIntegral_re (fc.intervalIntegrable ..)).symm

theorem single_channel (ε:ℝ) (z ζ:ℂ) (n k i:ℕ) (hk:k≤n) (zp:0≤z.re) (j:Fin 4) :
    (ShotIntBox.physicalCoefficients ε z ζ n k j * Complex.exp (-ritzRate z n k/128)^i).re=
    channel (i/128) (mode z (t0 ε z ζ) n k) (mode z (t1 ε z ζ) n k) (mode z (wt ε z ζ) n k) j := by
  let L:ℝ:=i/128
  let b:=ritzRate z n k
  let T:=t0 ε z ζ n k
  let Y:=t1 ε z ζ n k
  let W:=wt ε z ζ n k
  let e:=fun t:ℝ=>Complex.exp (-b*((L+t:ℝ):ℂ))
  have p := (ritz_physical_cell_phase z hk zp).2 i
  have P:Complex.exp (-b/128)^i=Complex.exp (-b*(L:ℂ)):=by simpa only [L,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat] using p
  obtain ⟨X,J,Z,Q⟩:=ritz_physical_channel_integrals b T Y W L
  rw [mul_comm,P];fin_cases j
  · change (_ * (T*_+Y*_)).re=_
    rw [X,integral_real _ (by fun_prop)]
    apply intervalIntegral.integral_congr;intro t _
    change (((T+t*Y)*e t)).re=(T*e t).re+t*(Y*e t).re
    rw [add_mul,mul_assoc,Complex.add_re,Complex.re_ofReal_mul]
  · change (_ * (Y*_)).re=_
    rw [J,integral_real _ (by fun_prop)]
    rfl
  · change (_ * (256*(T*_)+128*(Y*_))).re=_
    rw [Z,Complex.add_re]
    simp only [show (256:ℂ)=((256:ℝ):ℂ) by norm_num,show (128:ℂ)=((128:ℝ):ℂ) by norm_num,
      Complex.re_ofReal_mul]
    rw [integral_real _ (by fun_prop),integral_real _ (by fun_prop)]
    change _=256*_+128*_
    congr 1 <;> congr 1 <;> apply intervalIntegral.integral_congr <;> intro t _
    · change (((t:ℂ)*T)*e t).re=t*(T*e t).re
      rw [mul_assoc,Complex.re_ofReal_mul]
    · change (((t:ℂ)^2*Y)*e t).re=t^2*(Y*e t).re
      rw [←Complex.ofReal_pow,mul_assoc,Complex.re_ofReal_mul]
  · change (_*(W*_)).re=_
    rw [Q]
    rfl

theorem finite_channels (ε:ℝ) (z ζ:ℂ) (zp:0≤z.re) (i:ℕ) (j:Fin 4) :
    (∑ n∈range 33,∑ k:Fin (n+1),
      (ShotIntBox.physicalCoefficients ε z ζ n k.val j*Complex.exp (-ritzRate z n k.val/128)^i).re)=
    channel (i/128) (fun x=>(ritzFiniteEval z (t0 ε z ζ) x).re)
      (fun x=>(ritzFiniteEval z (t1 ε z ζ) x).re) (fun x=>(ritzFiniteEval z (wt ε z ζ) x).re) j := by
  have eq (A:RitzCoeffs) (x:ℝ) : total (fun n k=>mode z A n k.val x)=(ritzFiniteEval z A x).re := by
    simp [total,mode,ritzFiniteEval,Complex.re_sum]
  calc
    _ = total (fun n k=>channel (i/128) (mode z (t0 ε z ζ) n k.val) (mode z (t1 ε z ζ) n k.val) (mode z (wt ε z ζ) n k.val) j) := by
      apply sum_congr rfl;intro n _;apply sum_congr rfl;intro k _
      exact single_channel ε z ζ n k.val i (Nat.le_of_lt_succ k.isLt) zp j
    _ = _ := by
      rw [total_channel]
      · simp_rw [eq]
      all_goals intro n k;unfold mode;fun_prop

end RitzFiniteFields
end KS.Stability
