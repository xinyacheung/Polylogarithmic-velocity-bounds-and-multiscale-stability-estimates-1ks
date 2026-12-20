import KS.Stability.Localization.InteractionTimePrice
import KS.Stability.Localization.InteractionDual
open Set
namespace KS.Stability
/-- Fixed-band weighted mixture of the true spatial slots at one time.
No maximum over centers or shift lengths is ever moved into a time integral. -/
theorem local_interaction_weighted_price {ι : Type*} (I : Finset ι) (c G P R : ι→ℝ)
    {b e H s m C J A K : ℝ} (bp : 0≤b) (ep : 0≤e) (hp : 0≤H) (sp : 0≤s)
    (mp : 0≤m) (m4 : m≤4) (cp : 0≤C) (jp : 0≤J) (ac : 0≤A) (kp : 0≤K)
    (cc : ∀ i∈I,0≤c i) (_gc : ∀ i∈I,0≤G i) (_pc : ∀ i∈I,0≤P i)
    (jet : H^2≤A*(s+b^2)) (G2 : (∑ i∈I,(G i)^2)≤(J*H)^2) (P2 : (∑ i∈I,(P i)^2)≤J^2)
    (prices : ∀ i∈I,|R i|≤C*(G i*(6*b*(m*s)+8*(H*s)+2*e*(m*H))+
      P i*(4*b^2*(m*s)+8*b*(H*s)+4*e*b*(m*H)+4*s^2+4*e*H^2+(2*b/3)*K))) :
    |∑ i∈I,c i*R i|≤Real.sqrt (∑ i∈I,(c i)^2)*
      (C*J)*(32*(10+10*A)*(s^2+b^4+e^2)+b*K) := by
  let N := Real.sqrt (∑ i∈I,(c i)^2)
  let g := 6*b*(m*s)+8*(H*s)+2*e*(m*H)
  let p := 4*b^2*(m*s)+8*b*(H*s)+4*e*b*(m*H)+4*s^2+4*e*H^2+(2*b/3)*K
  have gp : 0≤g := by dsimp [g]; positivity
  have pp : 0≤p := by dsimp [p]; positivity
  have sum := Finset.sum_le_sum (s:=I) (fun i hi => mul_le_mul_of_nonneg_left (prices i hi) (cc i hi))
  have tri := Finset.abs_sum_le_sum_abs (fun i => c i*R i) I
  have absEq := Finset.sum_congr (s₁:=I) rfl (fun i hi => show |c i*R i|=c i*|R i| by rw [abs_mul,abs_of_nonneg (cc i hi)])
  rw [absEq] at tri
  have sg := local_interaction_weight_sum I c G (mul_nonneg jp hp) G2
  have sp' := local_interaction_weight_sum I c P jp P2
  have eq : (∑ i∈I,c i*(C*(G i*g+P i*p)))=C*((∑ i∈I,c i*G i)*g+(∑ i∈I,c i*P i)*p) := by
    rw [Finset.sum_mul,Finset.sum_mul,←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  change _≤∑ i∈I,c i*(C*(G i*g+P i*p)) at sum
  rw [eq] at sum
  have row : |∑ i∈I,c i*R i|≤N*(C*J)*(H*g+p) := by
    apply (tri.trans sum).trans
    apply (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right sg gp) (mul_le_mul_of_nonneg_right sp' pp)) cp).trans_eq
    dsimp [N]; ring
  have mg : H*g+p≤32*(H^2*s+b*H*s+b^2*s+e*H^2+e*b*H+s^2)+b*K := by
    dsimp only [g,p]
    nlinarith only [mul_le_mul_of_nonneg_right m4 (show 0≤b*H*s by positivity),
      mul_le_mul_of_nonneg_right m4 (show 0≤e*H^2 by positivity),
      mul_le_mul_of_nonneg_right m4 (show 0≤b^2*s by positivity),
      mul_le_mul_of_nonneg_right m4 (show 0≤e*b*H by positivity),mul_nonneg bp kp,
      show 0≤H^2*s by positivity,show 0≤e*H^2 by positivity,show 0≤b*H*s by positivity,
      show 0≤b^2*s by positivity,show 0≤e*b*H by positivity,sq_nonneg s]
  have pay := local_interaction_time_price sp ep ac jet
  apply row.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg cp jp))
  nlinarith only [mg,pay]
end KS.Stability
