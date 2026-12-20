import KS.Stability.Localization.InteractionPairPrices
namespace KS.Stability
/-- Pointwise prices for all reduced terms. Each summand contains exactly
one primitive or velocity increment available for dyadic square summation. -/
theorem local_interaction_remainder_price (u v : ℕ→ℝ) (ψ ψ' ψ'' A : ℝ)
    {ν η : ℝ} (vp : 0≤ν) (ep : 0≤η) :
    let Z := fun i => |v i|+|u i|
    let a := |v 0-u 0|
    |localInteractionRemainder ν η ψ ψ' ψ'' A u v|≤
      ν*(|ψ'| *a*Z 0*Z 2/2+|ψ| *a*(2*(Z 1*Z 2))+
        |ψ''| *|A| *(Z 0*Z 2)+|ψ'| *a*(Z 0*Z 2)+2*|ψ'| *|A| *(Z 1*Z 2))+
      η*(|ψ| *a*Z 0*Z 1/2+|ψ'| *|A| *(Z 0*Z 1))+
      |ψ| *|A| *(ν*(Z 2)^2+η*(Z 1)^2)+|ψ'| *|A| *(|v 0|^3+|u 0|^3)/3 := by
  intro Z a
  obtain ⟨d2,d1,d0,e12,e02,e01,mix,source,cube⟩ := local_interaction_pair_prices u v vp ep
  let D := v 2+u 2
  let e := v 1*v 2-u 1*u 2
  let F := v 0*v 2-u 0*u 2
  let w := v 0-u 0
  let H := -ψ'*w^2/2*D-ψ*w*((v 1-u 1)*D+e)-ψ''*A*F-ψ'*w*F-2*ψ'*A*e
  let P := ψ*w^2/2*(v 1+u 1)+ψ'*A*(v 0*v 1-u 0*u 1)
  let S := (-ν*(v 2)^2+η*(v 1)^2)-(-ν*(u 2)^2+η*(u 1)^2)
  let V := (v 0)^3-(u 0)^3
  have H0 : |H|≤|ψ'| *a*Z 0*Z 2/2+|ψ| *a*(2*(Z 1*Z 2))+
        |ψ''| *|A| *(Z 0*Z 2)+|ψ'| *a*(Z 0*Z 2)+2*|ψ'| *|A| *(Z 1*Z 2) := by
    let h₀ := -ψ'*w^2/2*D
    let h₁ := ψ*w*((v 1-u 1)*D+e)
    let h₂ := ψ''*A*F
    let h₃ := ψ'*w*F
    let h₄ := 2*ψ'*A*e
    have chain : |H|≤|h₀|+|h₁|+|h₂|+|h₃|+|h₄| := by
      change |h₀-h₁-h₂-h₃-h₄|≤_
      calc _ ≤ |h₀-h₁-h₂-h₃|+|h₄| := abs_sub .. 
           _ ≤ |h₀-h₁-h₂|+|h₃|+|h₄| := add_le_add_left (abs_sub _ _) _
           _ ≤ |h₀-h₁|+|h₂|+|h₃|+|h₄| := add_le_add_left (add_le_add_left (abs_sub _ _) _) _
           _ ≤ _ := add_le_add_left (add_le_add_left (add_le_add_left (abs_sub _ _) _) _) _
    apply chain.trans
    have p0 : |h₀|≤|ψ'| *a*Z 0*Z 2/2 := by
      calc _ = |ψ'| *a*a*|D|/2 := by simp only [h₀,abs_mul,abs_div,abs_neg,abs_pow,w,a,abs_of_pos (by norm_num : (0:ℝ)<2)]; ring
           _ ≤ _ := by gcongr
    have p1 : |h₁|≤|ψ| *a*(2*(Z 1*Z 2)) := by rw [show |h₁|=|ψ| *a*|(v 1-u 1)*D+e| by simp only [h₁,a,w,abs_mul]]; gcongr
    have p2 : |h₂|≤|ψ''| *|A| *(Z 0*Z 2) := by dsimp only [h₂]; rw [abs_mul,abs_mul]; gcongr
    have p3 : |h₃|≤|ψ'| *a*(Z 0*Z 2) := by dsimp only [h₃]; rw [abs_mul,abs_mul]; gcongr
    have p4 : |h₄|≤2*|ψ'| *|A| *(Z 1*Z 2) := by dsimp only [h₄]; simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; gcongr
    linarith only [p0,p1,p2,p3,p4]
  have P0 : |P|≤|ψ| *a*Z 0*Z 1/2+|ψ'| *|A| *(Z 0*Z 1) := by
    apply (abs_add_le ..).trans
    have first : |ψ*w^2/2*(v 1+u 1)|≤|ψ| *a*Z 0*Z 1/2 := by
      calc _ = |ψ| *a*a*|v 1+u 1|/2 := by simp only [abs_mul,abs_div,abs_pow,a,w,abs_of_pos (by norm_num : (0:ℝ)<2)]; ring
           _ ≤ _ := by have Z1 : |v 1+u 1|≤Z 1 := abs_add_le ..; gcongr
    have second : |ψ'*A*(v 0*v 1-u 0*u 1)|≤|ψ'| *|A| *(Z 0*Z 1) := by rw [abs_mul,abs_mul]; gcongr
    exact add_le_add first second
  change |ν*H+η*P+ψ*A*S+ψ'*A*V/3|≤_
  have tri : |ν*H+η*P+ψ*A*S+ψ'*A*V/3|≤|ν*H|+|η*P|+|ψ*A*S|+|ψ'*A*V/3| := by
    calc _ ≤ |ν*H+η*P+ψ*A*S|+|ψ'*A*V/3| := abs_add_le ..
         _ ≤ |ν*H+η*P|+|ψ*A*S|+|ψ'*A*V/3| := add_le_add_left (abs_add_le ..) _
         _ ≤ _ := add_le_add_left (add_le_add_left (abs_add_le ..) _) _
  apply tri.trans
  simp only [abs_mul,abs_div,abs_of_nonneg vp,abs_of_nonneg ep,abs_of_pos (by norm_num : (0:ℝ)<3)]
  gcongr
end KS.Stability
