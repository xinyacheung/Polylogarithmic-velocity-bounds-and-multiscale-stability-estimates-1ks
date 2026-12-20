import KS.Stability.Ritz.GramCache
import KS.Stability.Ritz.ModeSlotSound
open Complex Metric Finset
namespace KS.Stability.ForwardPhase
open ShotIntBox RitzGram
noncomputable def z : ℂ := ⟨1/2,Real.sqrt 3/2⟩
noncomputable def entry (ζ:ℂ) (n k:ℕ) : ℂ :=ritzBinPower (ritzSeriesEntry 0 z ζ) 1 n k
noncomputable def a (ζ:ℂ) (n k:ℕ) : ℂ :=entry ζ n k*(-ritzRate z n k)/2
noncomputable def Y (ζ:ℂ) (n k:ℕ) : ℂ :=a ζ n k/(ritzRate z n k)^2
noncomputable def T (ζ:ℂ) (n k:ℕ) : ℂ :=2*a ζ n k/(ritzRate z n k)^3
def yBox (n k:ℕ) : ShotIntBox :=
  scale ((RitzCauchyData.P1 n k).mul (cachedLap 0 n k)) (-1) 2
def tBox (n k:ℕ) : ShotIntBox :=
  ((RitzCauchyData.P1 n k).mul (cachedLap 1 n k)).neg

theorem mode_boxes {p:ℝ×ℝ} (hp:p∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ))
    {n:ℕ} (np:0<n) (nu:n≤6) (k:Fin (n+1)) :
    (yBox n k.val).Holds (Y (shotArg p) n k.val) ∧ (tBox n k.val).Holds (T (shotArg p) n k.val) := by
  let ζ:=shotArg p
  let b:=ritzRate z n k.val
  have zz : (⟨(1:ℝ)/2,Real.sqrt (3*(1:ℝ)^2+4*0)/2⟩:ℂ)=z:=by norm_num [z]
  have H:(RitzCauchyData.P1 n k.val).Holds (entry ζ n k.val):=by
    have H:= RitzCauchyData.actual_power_boxes (r:=1) (ε:=0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp 1 (by decide) n (by omega) k.val (by omega)
    rw [zz] at H;exact H
  have L (j:Fin 4):(cachedLap j.val n k.val).Holds ((j.val.factorial:ℂ)/b^(j.val+1)):=by
    rw [cachedLap_eq j n np (by omega) k]
    have K:=lapBox_holds (r:=1) (ε:=0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n k.val j.val
      (low_denom ⟨n,by omega⟩ np k)
    rw [zz] at K;exact K
  have nb:b≠0:=by
    have R:=ritz_bin_rate_real z (show k.val≤n by omega)
    change b.re=(n:ℝ)*(1/2:ℝ) at R
    intro h;rw [h,Complex.zero_re] at R;have : (0:ℝ)<n:=by exact_mod_cast np
    linarith
  constructor
  · have K:=scale_holds (holds_mul H (L 0)) (-1) 2 (by decide)
    change (yBox n k.val).Holds _;convert K using 1
    · rfl
    · simp only [Int.cast_neg,Int.cast_one,Int.cast_ofNat]
      change entry ζ n k.val*(-b)/2/b^2=(-1:ℂ)*(entry ζ n k.val*((0:ℕ).factorial/b^1))/2
      norm_num;field_simp [nb]
  · have K:=holds_neg (holds_mul H (L 1))
    change (tBox n k.val).Holds _;convert K using 1
    · rfl
    · change 2*(entry ζ n k.val*(-b)/2)/b^3= -(entry ζ n k.val*((1:ℕ).factorial/b^2))
      norm_num;field_simp [nb]
end KS.Stability.ForwardPhase
