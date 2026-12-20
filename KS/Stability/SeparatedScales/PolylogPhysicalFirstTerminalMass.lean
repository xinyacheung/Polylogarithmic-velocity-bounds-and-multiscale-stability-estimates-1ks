import KS.Stability.SeparatedScales.PolylogFirstTerminalDissipation
import KS.Stability.PhysicalSpace.ActualGalileanRectangleJets
open Set Filter MeasureTheory SchwartzMap
open scoped Topology ContDiff
namespace KS.Stability

/-- Return a small cylinder mass to a real physical terminal slice at the
unit spatial receiving scale. The full true past supplies the one
derivative used in the cutoff energy. -/
theorem actual_polylog_physical_first_terminal_mass :
    ∃ C J : ℝ,1≤C ∧ 1≤J ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (s x r ε : ℝ),0<r → r≤1 → 0<s-4*r^4 →
      let h := 2*r^3
      let F := physicalKSGalileanVelocity φ hφ 0 s
      (∀ t∈Icc (s-4*r^4) (s+h),∀ y∈Icc (x-1-8*r) (x+1+8*r),
        |F t y|≤(r^3)⁻¹) →
      3*J^2*r≤ε →
      (∫ t in (0:ℝ)..2,∫ y in (-1:ℝ)..1,(r^3*F (s+r^3*t) (x+y))^2)≤ε →
      r^6*(∫ y in x-1/2..x+1/2,(F (s+h) y)^2)≤192*C*ε := by
  obtain ⟨C,c1,energy⟩ := actual_polylog_first_terminal_dissipation
  obtain ⟨J,j1,jets⟩ := physicalKS_galilean_rectangle_jets_of_protected_amplitude
  refine ⟨C,J,c1,j1,?_⟩
  intro φ hφ s x r ε rp r1 sp h F cap small mass
  let L := r⁻¹
  have lp : 0<L := inv_pos.mpr rp
  have L1 : 1≤L := (one_le_inv₀ rp).mpr r1
  have sq : r^2≤1 := pow_le_one₀ rp.le r1
  have rl : r*L=1 := mul_inv_cancel₀ rp.ne'
  have rtime : r^4*L=r^3 := by dsimp only [L]; field_simp [rp.ne']
  have price : J^2*(2/L+r^2*L)=3*J^2*r := by
    dsimp only [L]; field_simp [rp.ne']; ring
  let U := finiteProtectedHLSlowVelocity φ hφ 0 s x r L
  have field (t y : ℝ) : U t y=r^3*F (s+r^3*t) (x+y) := by
    change r^3*F (s+r^4*(L*t)) (x+r*(L*y))=_
    rw [←mul_assoc, rtime,←mul_assoc r L y,rl,one_mul]
  have Jbound := jets φ hφ 0 s (a:=s) (b:=s+h) (u:=x-1) (v:=x+1) rp sq sp cap
  have H := energy φ hφ 0 s x r L J ε L1 (sp.trans_le (sub_le_self _ (by positivity))) sq
    (zero_le_one.trans j1) (price ▸ small)
  have caps (t : ℝ) (ht : t∈Icc (0:ℝ) 2) (y : ℝ) (hy : y∈Icc (-1:ℝ) 1) :
      |U t y|≤2 ∧ |deriv (U t) y|≤J*L := by
    let T := s+r^3*t
    have oldT : T∈Icc s (s+h) := by
      refine ⟨le_add_of_nonneg_right (mul_nonneg (pow_nonneg rp.le _) ht.1),?_⟩
      change s+r^3*t≤s+2*r^3
      have A := mul_le_mul_of_nonneg_left ht.2 (pow_nonneg rp.le 3)
      linarith only [A]
    have oldY : x+y∈Icc (x-1) (x+1) := ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
    have Tpos : 0<T := sp.trans_le ((sub_le_self _ (by positivity)).trans oldT.1)
    let N := physicalKSNormalizedVelocity φ hφ 0 s x r (L*t)
    have pos : 0<s+r^4*(L*t) := by rwa [←mul_assoc,rtime]
    have hc : ContDiff ℝ 4 N := physicalKSNormalizedVelocity_space_smooth φ hφ pos
    have chain := congrFun (iteratedDeriv_comp_const_mul (hc.of_le (show (1:ℕ∞ω)≤4 by norm_num)) L) y
    change iteratedDeriv 1 (U t) y=L^1*iteratedDeriv 1 N (L*y) at chain
    have j := physicalKS_normalized_positive_jet_scaling φ hφ (p:=0) (x₀:=x) pos 1 (by decide) (by decide) (L*y)
    change iteratedDeriv 1 N (L*y)=r^4*iteratedDeriv 1 (physicalKSHeightSlope φ hφ (s+r^4*(L*t)))
      (x+r*(L*y)+0*((s+r^4*(L*t))-s)) at j
    rw [←mul_assoc,rtime,←mul_assoc r L y,rl,one_mul,zero_mul,add_zero] at j
    rw [j,pow_one,iteratedDeriv_one] at chain
    constructor
    · rw [field,abs_mul,abs_of_pos (pow_pos rp 3)]
      have A := cap T ⟨(sub_le_self _ (by positivity)).trans oldT.1,oldT.2⟩ (x+y)
        ⟨by linarith only [oldY.1,rp],by linarith only [oldY.2,rp]⟩
      exact ((mul_le_mul_of_nonneg_left A (pow_nonneg rp.le 3)).trans_eq (mul_inv_cancel₀ (pow_ne_zero _ rp.ne'))).trans (by norm_num)
    · rw [chain,iteratedDeriv_one,abs_mul,abs_of_pos lp,abs_mul,abs_of_pos (pow_pos rp 4)]
      have A := Jbound T oldT (x+y) oldY 1 (by norm_num)
      simp only [zero_mul,add_zero,iteratedDeriv_one] at A
      have B := mul_le_mul_of_nonneg_left A (pow_nonneg rp.le 4)
      have norm : r^4*(J/r^(1+3))=J := by norm_num; field_simp [rp.ne']
      rw [norm] at B
      exact (mul_le_mul_of_nonneg_left B lp.le).trans_eq (mul_comm ..)
  have mass' : (∫ t in (0:ℝ)..2,∫ y in (-1:ℝ)..1,(U t y)^2)≤ε := by
    simpa only [field] using mass
  have pay := H caps mass'
  have E : U 2=(fun y => r^3*F (s+h) (x+y)) := by
    funext y
    rw [field,show r^3*2=h by dsimp only [h]; ring]
  change (∫ y in (-(1/2):ℝ)..1/2,(U 2 y)^2)≤_ at pay
  have square (y : ℝ) : (U 2 y)^2=r^6*(F (s+h) (x+y))^2 := by rw [E]; ring
  simp only [square,intervalIntegral.integral_const_mul] at pay
  have move := intervalIntegral.integral_comp_add_mul (fun y => (F (s+h) y)^2)
    (a:=(-(1/2):ℝ)) (b:=1/2) (by norm_num : (1:ℝ)≠0) x
  simp only [one_mul,inv_one,one_smul,←sub_eq_add_neg] at move
  rwa [move] at pay

end KS.Stability
