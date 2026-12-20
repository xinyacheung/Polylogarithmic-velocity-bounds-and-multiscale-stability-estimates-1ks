import KS.Stability.Ritz.TruncatedJets
open Set Complex Finset
namespace KS.Stability.ForwardPhase
theorem ratio7 {j : ℕ} (hj : j≤4) {n : ℕ} (hn : 7≤n) :
    ((n:ℝ)+1)^j / 4^(n+1) ≤ (n:ℝ)^j / 4^n := by
  have pp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have h : (n:ℝ)+1≤(8/7)*(n:ℝ) := by
    have : (7:ℝ)≤n := by exact_mod_cast hn
    linarith
  have B:=pow_le_pow_left₀ (show (0:ℝ)≤n+1 by positivity) h j
  rw [mul_pow] at B
  have C : (8/7:ℝ)^j≤4 := by interval_cases j <;> norm_num
  have T:=B.trans (mul_le_mul_of_nonneg_right C (pow_nonneg pp.le j))
  rw [pow_succ (4:ℝ)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right T (show (0:ℝ)≤4^n by positivity)]

theorem mass_tail7 {a : ℕ→ℝ} {M x decay : ℝ} (nn : ∀ k,0≤a k)
    (sa : Summable a) (total : ∑' k,a k≤M) (hx : 0≤x) (hl : 0≤decay)
    (j : ℕ) (hj : j≤4) :
    let c:=(7:ℝ)^j/4^7*Real.exp (-7*decay*x)
    let t:=fun k : ℕ=>a (k+7)*(((k+7:ℕ):ℝ)^j/4^(k+7))*Real.exp (-((k+7:ℕ):ℝ)*decay*x)
    Summable t ∧ ∑' k,t k≤M*c := by
  intro c t
  have hc : 0≤c := by dsimp [c];positivity
  have S : Summable (fun k=>a (k+7)) := (summable_nat_add_iff 7).mpr sa
  have L (k : ℕ) : (((k+7:ℕ):ℝ)^j/4^(k+7))≤(7:ℝ)^j/4^7 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      apply le_trans _ ih
      simpa only [Nat.succ_add,Nat.cast_succ] using ratio7 hj (show 7≤k+7 by omega)
  have bound (k : ℕ) : t k≤a (k+7)*c := by
    have le : -((k+7:ℕ):ℝ)*decay*x≤ -7*decay*x := by push_cast;nlinarith [mul_nonneg (show 0≤(k:ℝ) by positivity) (mul_nonneg hl hx)]
    dsimp [t,c];rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (L k) (Real.exp_le_exp.mpr le) (Real.exp_pos _).le (by positivity)) (nn _)
  have nt (k : ℕ) : 0≤t k := by dsimp [t];exact mul_nonneg (mul_nonneg (nn _) (by positivity)) (Real.exp_pos _).le
  have B:=S.mul_right c
  have T:=Summable.of_nonneg_of_le nt bound B
  refine ⟨T,(T.tsum_le_tsum bound B).trans ?_⟩
  rw [tsum_mul_right]
  apply mul_le_mul_of_nonneg_right _ hc
  have eq:=sa.sum_add_tsum_nat_add 7
  have h:=Finset.sum_nonneg (s:=Finset.range 7) (fun k _=>nn k)
  linarith

theorem mode_tail7 (ε : ℝ) (z ζ : ℂ) (zp : 0≤z.re) (zcap : ‖z‖≤101/100) (cap : ‖ζ‖≤1/2)
    (bound : ∀ n,shockRowMass (shockCoefficients ε z) n≤(1/5:ℝ)^n)
    (p j : ℕ) (hj : j≤4) (x : ℝ) (hx : 0≤x) :
    let l:=RitzMode.powerLayer (ritzTrueLayer ε z ζ) p
    let tail:=fun k=>‖RitzMode.value (l (k+7)) x j‖
    Summable tail ∧ ∑' k,tail k ≤ 21^p*((101/100:ℝ)*7)^j/4^7*Real.exp (-7*z.re*x) := by
  intro l tail
  let a:=fun n=>(4:ℝ)^n*RitzMode.mass (l n)
  obtain ⟨nn,sa,total⟩:=ritz_true_power_mass ε z ζ cap bound p
  let c:=(7:ℝ)^j/4^7*Real.exp (-7*z.re*x)
  let t:=fun k : ℕ=>a (k+7)*(((k+7:ℕ):ℝ)^j/4^(k+7))*Real.exp (-((k+7:ℕ):ℝ)*z.re*x)
  obtain ⟨S,P⟩:=mass_tail7 (a:=a) nn sa total hx zp j hj
  change Summable t at S
  change ∑' k,t k≤(21:ℝ)^p*c at P
  have B (k : ℕ) : tail k≤(101/100:ℝ)^j*t k := by
    have H:=RitzMode.good_power _ (ritz_true_mode_good ε z ζ zcap) p (k+7)
    apply (RitzMode.bound_value _ H j x).trans_eq
    dsimp only [t,a,l];rw [mul_pow];field_simp
  have HS:=S.mul_left ((101/100:ℝ)^j)
  have T:=Summable.of_nonneg_of_le (fun k=>norm_nonneg _) B HS
  refine ⟨T,(T.tsum_le_tsum B HS).trans ?_⟩
  rw [tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left P (by positivity : 0≤(101/100:ℝ)^j)).trans_eq
  dsimp only [c];rw [mul_pow];ring

theorem physical_jet_tail7 (ε : ℝ) (z ζ : ℂ) (zp : 0≤z.re) (z1 : z.re≤1)
    (zcap : ‖z‖≤101/100) (cap : ‖ζ‖≤1/2)
    (bound : ∀ n,shockRowMass (shockCoefficients ε z) n≤(1/5:ℝ)^n)
    (p j : ℕ) (hj : j≤4) (x : ℝ) (hx : 0≤x) :
    let l:=RitzMode.powerLayer (ritzTrueLayer ε z ζ) p
    let P:=fun y : ℝ=>(-1+(∑' n,shockSpatialLayer ε z ζ 0 n y).re)^p
    |iteratedDeriv j P x-(∑ n∈range 7,RitzMode.value (l n) x j).re| ≤
      21^p*((101/100:ℝ)*7)^j/4^7*Real.exp (-7*z.re*x) := by
  intro l P
  have inside : x∈Ioi (-Real.log 2) := (neg_neg_of_pos (Real.log_pos (by norm_num))).trans_le hx
  have eq:=ritz_physical_power_jets ε z ζ zp z1 zcap cap bound p j x inside
  rw [eq]
  let f:=fun n=>RitzMode.value (l n) x j
  have H:=ritz_uniform_power_jets ε z ζ zp z1 zcap cap bound p j x inside
  have S : Summable f := H.1.of_norm
  have tail:=mode_tail7 ε z ζ zp zcap cap bound p j hj x hx
  have F:=S.sum_add_tsum_nat_add 7
  change |(∑' n,f n).re-(∑ n∈range 7,f n).re|≤_
  rw [←F,Complex.add_re,add_sub_cancel_left]
  exact ((Complex.abs_re_le_norm _).trans (norm_tsum_le_tsum_norm tail.1)).trans tail.2

end KS.Stability.ForwardPhase
