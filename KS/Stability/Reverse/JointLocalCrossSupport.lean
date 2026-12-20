import KS.Stability.Reverse.JointLocalFreeFeetTransfer
open Set
namespace KS.Stability

/-- In coordinates centered on a genuine moving marker and oriented toward
a free incoming ray, the velocity comparison reads only the two heights
at 0 and b. Concavity is needed only on the segment joining the paths. -/
theorem reverse_joint_local_cross_support (F G : ℝ → ℝ)
    {h T E b d p v : ℝ} (hp : 0<h) (tp : 0<T) (bp : 0<b) (bd : b≤d)
    (cf : ConcaveOn ℝ (Icc 0 d) (fun z => G z-z^2/(2*T)))
    (close₀ : |F 0-G 0|≤E) (closeB : |F b-G b|≤E)
    (actual : F b≤F 0+p*b+b^2/(2*h))
    (free : G 0≤G d-v*d+d^2/(2*T)) :
    v-p≤d/T+2*E/b+b/(2*h) := by
  have dp := lt_of_lt_of_le bp bd
  let c := b/d
  have cp : 0 ≤ c := div_nonneg bp.le dp.le
  have c1 : c ≤ 1 := (div_le_one dp).2 bd
  have cd : c*d=b := div_mul_cancel₀ _ dp.ne'
  have gl := cf.2 (show (0:ℝ) ∈ Icc 0 d from ⟨le_rfl,dp.le⟩)
    (show d ∈ Icc 0 d from ⟨dp.le,le_rfl⟩) (sub_nonneg.mpr c1) cp (by ring : 1-c+c=1)
  simp only [smul_eq_mul,mul_zero,zero_add,zero_pow (by decide : 2≠0),zero_div,sub_zero,cd] at gl
  have fm := mul_le_mul_of_nonneg_left free cp
  have va : c*(v*d)=v*b := by rw [←cd]; ring
  have bT : c*(d^2/(2*T))=b*d/(2*T) := by rw [←cd]; ring
  have g : b*v-b*d/T ≤ G b-G 0 := by
    have iz : 2*(b*d/(2*T))=b*d/T := by ring
    nlinarith only [gl,fm,va,bT,iz,div_nonneg (sq_nonneg b) (by positivity : 0≤2*T)]
  apply (mul_le_mul_iff_left₀ bp).mp
  have eq : (d/T+2*E/b+b/(2*h))*b = b*d/T+2*E+b^2/(2*h) := by
    field_simp
  nlinarith only [g,actual,(abs_le.mp close₀).2,(abs_le.mp closeB).1,eq]

end KS.Stability
