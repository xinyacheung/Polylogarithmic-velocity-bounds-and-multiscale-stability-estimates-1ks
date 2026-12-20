import KS.Stability.SeparatedScales.PolylogPathMeanStep
open Finset
namespace KS.Stability
/-- Replacing a physical minimizing segment by the straight path with
the same two endpoints yields the variance bound with exact cost 4D/h. -/
theorem polylog_path_variance (s : Finset ℕ) (v r e : ℕ→ℝ) (h D : ℝ)
    (hp : 0<h) (cp : 0<s.card)
    (lo : ∀ i∈s,-D≤r i) (hi : ∀ i∈s,e i≤D) :
    let k := (s.card:ℝ)
    let m := (∑ i∈s,v i)/k
    (∑ i∈s,(h/2*(v i)^2+r i))≤(∑ i∈s,(h/2*m^2+e i)) →
    (∑ i∈s,(v i-m)^2)≤k*(4*D/h) := by
  intro k m best
  have kp : 0<k := by dsimp only [k]; exact_mod_cast cp
  have avg : k*m=∑ i∈s,v i := by dsimp only [m]; field_simp
  have lower := Finset.sum_le_sum lo
  have upper := Finset.sum_le_sum hi
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at best
  simp only [Finset.sum_const,nsmul_eq_mul] at lower upper
  have variance : (∑ i∈s,(v i-m)^2)=(∑ i∈s,(v i)^2)-k*m^2 := by
    calc
      _ = ∑ i∈s,(((v i)^2-2*m*v i)+m^2) := by apply Finset.sum_congr rfl; intros; ring
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,←avg]
        dsimp only [k]; ring
  rw [variance,←mul_div_assoc,le_div_iff₀ hp]
  change h/2*(∑ i∈s,(v i)^2)+(∑ i∈s,r i)≤k*(h/2*m^2)+(∑ i∈s,e i) at best
  change k*(-D)≤∑ i∈s,r i at lower
  change (∑ i∈s,e i)≤k*D at upper
  nlinarith only [best,lower,upper]

end KS.Stability
