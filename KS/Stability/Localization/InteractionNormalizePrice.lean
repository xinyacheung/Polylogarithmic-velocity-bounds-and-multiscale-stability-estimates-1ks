import KS.Stability.Localization.InteractionRemainderPrice
namespace KS.Stability
/-- Each divided source has one available interval weight. The leading
length divisor is common to all terms, including the cubic cutoff flux. -/
theorem local_interaction_normalize_price (u v : ℕ→ℝ) (ψ ψ' ψ'' A : ℝ)
    {e C b den G P : ℝ} (ep : 0≤e) (cp : 0≤C) (bp : 0≤b) (dp : 0<den) (_gp : 0≤G) (_pp : 0≤P)
    (k0 : |ψ|≤C) (k1 : |ψ'|≤C*b) (k2 : |ψ''|≤C*b^2)
    (hs : |v 0-u 0|/den≤G) (ha : |A|/den≤P) :
    let Z := fun i => |v i|+|u i|
    let S := (3*b/2)*(Z 0*Z 2)+2*(Z 1*Z 2)+(e/2)*(Z 0*Z 1)
    let T := b^2*(Z 0*Z 2)+2*b*(Z 1*Z 2)+e*b*(Z 0*Z 1)+(Z 2)^2+e*(Z 1)^2+
      (b/3)*(|v 0|^3+|u 0|^3)
    |localInteractionRemainder 1 e ψ ψ' ψ'' A u v|/den≤C*(G*S+P*T) := by
  intro Z S T
  have p := local_interaction_remainder_price u v ψ ψ' ψ'' A zero_le_one ep
  have g : |v 0-u 0|≤G*den := (div_le_iff₀ dp).mp hs
  have h : |A|≤P*den := (div_le_iff₀ dp).mp ha
  have zp (i : ℕ) : 0≤Z i := add_nonneg (abs_nonneg _) (abs_nonneg _)
  let a := |v 0-u 0|
  let V := |v 0|^3+|u 0|^3
  change _ ≤ 1*(|ψ'| *a*Z 0*Z 2/2+|ψ| *a*(2*(Z 1*Z 2))+|ψ''| *|A| *(Z 0*Z 2)+|ψ'| *a*(Z 0*Z 2)+2*|ψ'| *|A| *(Z 1*Z 2))+
    e*(|ψ| *a*Z 0*Z 1/2+|ψ'| *|A| *(Z 0*Z 1))+|ψ| *|A| *(1*(Z 2)^2+e*(Z 1)^2)+|ψ'| *|A| *V/3 at p
  have Gn : 0≤a := abs_nonneg _
  have Vn : 0≤V := add_nonneg (pow_nonneg (abs_nonneg _) 3) (pow_nonneg (abs_nonneg _) 3)
  apply (div_le_iff₀ dp).mpr
  apply p.trans
  calc _ ≤ 1*((C*b)*(G*den)*Z 0*Z 2/2+C*(G*den)*(2*(Z 1*Z 2))+(C*b^2)*(P*den)*(Z 0*Z 2)+(C*b)*(G*den)*(Z 0*Z 2)+2*(C*b)*(P*den)*(Z 1*Z 2))+
        e*(C*(G*den)*Z 0*Z 1/2+(C*b)*(P*den)*(Z 0*Z 1))+C*(P*den)*(1*(Z 2)^2+e*(Z 1)^2)+(C*b)*(P*den)*V/3 := by
          gcongr
       _ = _ := by dsimp only [S,T,V]; ring
end KS.Stability
