import KS.Stability.FiniteIntervals.HLFirstBirthLower
import KS.Stability.FiniteIntervals.HLPhysicalUpper
open Set Filter MeasureTheory SchwartzMap
open scoped Topology ContDiff
namespace KS.Stability

/-- Two-sided short Hopf–Lax comparison on an actual positive KS strip.
The natural radius r and receiving length 1/r make the physical age
exactly 2 r³, and the clipped birth interval has fixed physical radius. -/
theorem actual_polylog_physical_short_hopf_lax :
    ∃ C : ℝ,1≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (s x r : ℝ),0<r → r≤1 → 0<s-4*r^4 →
      let h := 2*r^3
      let F := physicalKSGalileanHeight φ hφ 0 s
      (∀ t∈Icc (s-4*r^4) (s+h),∀ y∈Icc (x-11-8*r) (x+11+8*r),
        |physicalKSGalileanVelocity φ hφ 0 s t y|≤(r^3)⁻¹) →
      let Q := finiteProtectedHLValue (F s) (x-11) (x+11) h x
      r^2*|F (s+h) x-Q|≤
        C*(Real.sqrt (2*r⁻¹*Real.log (2+2*r⁻¹))+2*(r^2)^2*r⁻¹+Real.sqrt r⁻¹) := by
  obtain ⟨A,A1,lower⟩ := finite_HL_first_birth_lower
  let B := 2*(1+rayKernelCost 3+rayKernelCost 1)
  let C := max A B
  refine ⟨C,A1.trans (le_max_left ..),?_⟩
  intro φ hφ s x r rp r1 sp h F cap Q
  let L := r⁻¹
  have lp : 0<L := inv_pos.mpr rp
  have L1 : 1≤L := (one_le_inv₀ rp).mpr r1
  have sq : r^2≤1 := by nlinarith only [r1,rp, mul_nonneg rp.le (sub_nonneg.mpr r1)]
  have scale : r*L=1 := mul_inv_cancel₀ rp.ne'
  have age : 2*(r^4*L)=h := by
    dsimp only [L,h]
    field_simp [rp.ne']
  have X (z : ℝ) : x+r*(L*z)=x+z := by rw [←mul_assoc,scale,one_mul]
  have low := lower φ hφ 0 s s x (x-11) (x+11) r L rp sq L1 sp
    (by rw [scale]; linarith) (by rw [scale]; linarith)
  have qc : r^2*(Q-F (s+h) x)≤
      A*(Real.sqrt (2*L*Real.log (2+2*L))+2*(r^2)^2*L) := by
    have H := low (by rw [age]; exact fun t ht y hy => cap t ht y hy) x
      ⟨by have H := mul_nonneg (by norm_num : (0:ℝ)≤6) (mul_nonneg rp.le lp.le); linarith only [H],
       by have H := mul_nonneg (by norm_num : (0:ℝ)≤6) (mul_nonneg rp.le lp.le); linarith only [H]⟩
    change r^2*(finiteProtectedHLValue (F s) (x-11) (x+11) (2*(r^4*L)) x-
      F (s+2*(r^4*L)) x)≤_ at H
    simpa only [age,Q] using H
  have upper := finite_HL_physical_upper φ hφ 0 s x r L (-11) 11 0 1 rp r1 L1
    (sp.trans_le (sub_le_self s (by positivity))) zero_le_one (by norm_num)
    (fun t ht y hy => by
      have m := mul_le_mul_of_nonneg_left ht.2 lp.le
      have T' : s+r^4*(L*t)∈Icc (s-4*r^4) (s+h) := by
        constructor
        · nlinarith only [mul_nonneg (pow_nonneg rp.le 4) (mul_nonneg lp.le ht.1),pow_nonneg rp.le 4]
        · have e := mul_le_mul_of_nonneg_left m (pow_nonneg rp.le 4)
          rw [show r^4*(L*2)=h by rw [←age]; ring] at e
          exact add_le_add le_rfl e
      have Y : x+r*(L*y)∈Icc (x-11-8*r) (x+11+8*r) := by
        rw [X]
        exact ⟨by linarith only [hy.1,rp],by linarith only [hy.2,rp]⟩
      rw [abs_mul,abs_of_pos (pow_pos rp 3)]
      exact (mul_le_mul_of_nonneg_left (cap _ T' _ Y) (pow_nonneg rp.le 3)).trans_eq (mul_inv_cancel₀ (pow_ne_zero _ rp.ne')))
  dsimp only at upper
  rw [X,X,X,add_zero,show r^4*(L*2)=h by rw [←age]; ring] at upper
  simp only [←sub_eq_add_neg,mul_one] at upper
  have qu : r^2*(F (s+h) x-Q)≤B*Real.sqrt L := by
    change F (s+h) x-Q≤B*Real.sqrt L/r^2 at upper
    simpa only [mul_comm] using (le_div_iff₀ (sq_pos_of_pos rp)).mp upper
  have ae : r^2*|F (s+h) x-Q|=|r^2*(F (s+h) x-Q)| := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
  rw [ae,abs_le]
  let S := Real.sqrt (2*L*Real.log (2+2*L))+2*(r^2)^2*L
  have Sp : 0≤S := by dsimp only [S]; positivity
  have Cp : 0≤C := zero_le_one.trans (A1.trans (le_max_left ..))
  have Lp : 0≤Real.sqrt L := Real.sqrt_nonneg _
  change -(C*(S+Real.sqrt L))≤r^2*(F (s+h) x-Q) ∧ r^2*(F (s+h) x-Q)≤C*(S+Real.sqrt L)
  constructor
  · have H := mul_le_mul_of_nonneg_right (le_max_left A B) Sp
    have J := mul_nonneg Cp Lp
    dsimp only [S] at H J ⊢
    linarith only [qc,H,J]
  · have H := mul_le_mul_of_nonneg_right (le_max_right A B) Lp
    have J := mul_nonneg Cp Sp
    dsimp only [S] at H J ⊢
    linarith only [qu,H,J]

end KS.Stability
