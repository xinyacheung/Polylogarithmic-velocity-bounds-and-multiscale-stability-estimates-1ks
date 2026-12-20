import KS.Stability.SeparatedScales.ForwardPhasePhysicalSix
open Complex Finset Set MeasureTheory
namespace KS.Stability.ForwardPhase

theorem bin_one (a:ℕ→ℕ→ℂ) (n k:ℕ) (hk:k≤n):ritzBinPower a 1 n k=a n k:=by
  change (∑ i∈range (n+1),ritzBins i (n-i) (a i) (ritzBinPower a 0 (n-i)) k)=a n k
  rw [sum_eq_single n]
  · simp only [Nat.sub_self,ritzBins,ritzBinPower]
    let j:Fin (n+1):=⟨k,Nat.lt_succ_of_le hk⟩
    rw [sum_eq_single j]
    · simp [j]
    · intro i _ ne
      have neq:i.val≠k:=by intro he;apply ne;exact Fin.ext he
      apply sum_eq_zero;intro x _
      by_cases hx:x=0
      · simp [hx,neq]
      · simp [hx]
    · simp
  · intro j jh ne
    have pos:n-j≠0:=by have J:=mem_range.mp jh;omega
    simp [ritzBins,ritzBinPower,pos]
  · simp

theorem six_real (ζ:ℂ) (x:ℝ):star (sixV ζ x)=sixV ζ x:=by
  let l:=ritzTrueLayer 0 z ζ
  have E (n:ℕ):RitzMode.value (RitzMode.powerLayer l 1 n) x 1=RitzMode.value (l n) x 1:=by
    rw [←ritz_bin_power_value,←ritz_series_bin_value]
    unfold ritzBinValue;apply sum_congr rfl;intro k hk
    rw [bin_one _ _ _ (by have :=k.isLt;omega)]
  have J (n:ℕ):star (RitzMode.value (l n) x 1)=RitzMode.value (l n) x 1:=by
    cases n with
    | zero=>simp [l,ritzTrueLayer,RitzMode.value,RitzMode.eval]
    | succ n=>rw [show RitzMode.value (l (n+1)) x 1=shockSpatialLayer 0 z ζ 1 n x from ritz_true_layer_value ..]
              exact shock_series_real_layers .. 
  have H:=six_layer_jet ζ x
  change 2*sixV ζ x=∑ n∈range 7,RitzMode.value (RitzMode.powerLayer l 1 n) x 1 at H
  simp_rw [E] at H
  have Q:=congrArg (starRingEnd ℂ) H
  simp only [map_mul,map_ofNat,map_sum,starRingEnd_apply,J] at Q
  rw [←H] at Q
  exact mul_left_cancel₀ (by norm_num : (2:ℂ)≠0) Q

theorem six_cast (ζ:ℂ) (x:ℝ):((sixV ζ x).re:ℂ)=sixV ζ x:=by
  have S:=congrArg Complex.im (six_real ζ x)
  change -(sixV ζ x).im=(sixV ζ x).im at S
  apply Complex.ext
  · rfl
  · change 0=(sixV ζ x).im;linarith
end KS.Stability.ForwardPhase
