import KS.Stability.SeparatedScales.ForwardPhaseFiniteReceipts
open Complex Metric
namespace KS.Stability.ForwardPhase

theorem finite_prices {p:ℝ×ℝ} (hp:p∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ)) :
    let ζ:=shotArg p
    let c:=(c6 ζ).re
    let b:=(row6 ζ).re
    let k:=(kernel6 ζ).re
    let h:=(inner6 ζ).re
    0.65≤c ∧ c≤0.653 ∧ 0≤b ∧ b≤1.124 ∧ k≤1.975 ∧ 1.446≤h ∧ k-2*h/c+b^2/c^2≤0.64 := by
  intro ζ c b k h
  obtain ⟨C,B,K,H⟩:=four_boxes hp
  rw [box_cb6] at C;rw [box_rb6] at B;rw [box_kb6] at K;rw [box_ib6] at H
  have C':=abs_le.mp C.1;have B':=abs_le.mp B.1
  have K':=abs_le.mp K.1;have H':=abs_le.mp H.1
  change _ ≤ (shotScale:ℝ)*c-_ ∧ _ ≤ _ at C'
  change _ ≤ (shotScale:ℝ)*b-_ ∧ _ ≤ _ at B'
  change _ ≤ (shotScale:ℝ)*k-_ ∧ _ ≤ _ at K'
  change _ ≤ (shotScale:ℝ)*h-_ ∧ _ ≤ _ at H'
  norm_num [shotScale] at C' B' K' H'
  have cl:0.65≤c:=by linarith only [C'.1]
  have cu:c≤0.653:=by linarith only [C'.2]
  have bl:0≤b:=by linarith only [B'.1]
  have bu:b≤1.124:=by linarith only [B'.2]
  have ku:k≤1.975:=by linarith only [K'.2]
  have hl:1.446≤h:=by linarith only [H'.1]
  refine ⟨cl,cu,bl,bu,ku,hl,?_⟩
  have cp:0<c:=by linarith
  have a:4.42≤2*h/c:=(le_div_iff₀ cp).mpr (by linarith only [cu,hl])
  have q: b^2/c^2≤3:=by
    apply (div_le_iff₀ (sq_pos_of_pos cp)).mpr
    nlinarith only [pow_le_pow_left₀ bl bu 2,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.65) cl 2]
  linarith only [a,q,ku]
end KS.Stability.ForwardPhase