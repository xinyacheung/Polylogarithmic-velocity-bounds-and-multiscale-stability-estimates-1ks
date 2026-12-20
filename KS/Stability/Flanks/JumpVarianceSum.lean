import KS.Stability.Flanks.JumpShortWindow
open Set Filter MeasureTheory SchwartzMap Finset
namespace KS.Stability

theorem macro_flank_sum_variance_budget {V T rad B C n:ℝ}
    (vp:0<V) (tp:0≤T) (bp:0≤B)
    (count:n*(V^2*rad)≤12*(1+4*(C+9))*T*V^(3-1/24000:ℝ)) :
    2*n*(B*T*rad*V^(2-2/24000:ℝ))
      ≤24*(1+4*(C+9))*B*T^2*V^(3-3/24000:ℝ) := by
  let d:=V^(-(2/24000):ℝ)
  have dp:0≤d:=Real.rpow_nonneg vp.le _
  have red:V^(2-2/24000:ℝ)=V^2*d:=by
    dsimp only [d];rw [show (2-2/24000:ℝ)=2+ -(2/24000) by ring,Real.rpow_add vp];norm_num
  have fuse:V^(3-1/24000:ℝ)*d=V^(3-3/24000:ℝ):=by
    dsimp only [d];rw [←Real.rpow_add vp];congr 1;ring
  have K:=mul_le_mul_of_nonneg_right count (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) bp) tp) dp)
  rw [red,←fuse];nlinarith only [K]

theorem macro_flank_sum_two_wings {ι:Type*} [Fintype ι] (I:ι→Finset ℕ)
    (Q:ι→ℕ→Bool→ℝ) (P:ℝ) (price:∀ i,∀ n∈I i,∀ side:Bool,Q i n side≤P):
    (∑ i,∑ n∈I i,(Q i n true+Q i n false))≤2*((∑ i,(I i).card):ℝ)*P := by
  calc _≤∑ i,∑ _n∈I i,(P+P):=Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun n hn=>add_le_add (price i n hn true) (price i n hn false)))
       _= _ := by simp only [Finset.sum_const,nsmul_eq_mul,←Finset.sum_mul];ring

end KS.Stability
