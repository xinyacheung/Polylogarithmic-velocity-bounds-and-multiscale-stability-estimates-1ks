import KS.Stability.FiniteIntervals.HLTrueTerminalSlice
import KS.Stability.FiniteIntervals.HLChildVelocityCap
import KS.Stability.FiniteIntervals.HLBoxScale
import KS.Stability.PhysicalSpace.ActualGalileanRectangleJets
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Uniform physical terminal slice from a true old-frame cap and a
receiving-frame spacetime mass. Its first derivative is obtained from the
old positive history, with radius r/2 and a fixed universal loss. -/
theorem finite_HL_physical_terminal_slice :
    ∃ C J : ℝ, 1≤C ∧ 1≤J ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p s x₀ q r L B : ℝ), 0<r → r^2≤1 → 1≤L → 0<s-4*r^4 →
      |q|≤(r^3)⁻¹ → r^2*L≤L^(-(6/25:ℝ)) →
      let T := r^4*L
      let W := r*L
      let V := physicalKSGalileanVelocity φ hφ (p+q) s
      (∀ t∈Icc (s-4*r^4) (s+2*T),∀ x∈Icc (x₀-7*W) (x₀+7*W),
        |physicalKSGalileanVelocity φ hφ p s t x|≤(r^3)⁻¹) →
      (∫ t in s..s+2*T,∫ x in x₀-W..x₀+W,(V t x)^2)≤(L^2/r)*B*L^(-(6/25:ℝ)) →
      r^5*(∫ x in x₀-W/2..x₀+W/2,(V (s+2*T) x)^2)≤
        32*C*(2*B+12*(16*J)^2)*L^(19/25:ℝ) := by
  obtain ⟨C,c1,terminal⟩ := finite_HL_true_terminal_slice
  obtain ⟨J,j1,jets⟩ := physicalKS_galilean_rectangle_jets_of_protected_amplitude
  refine ⟨C,J,c1,j1,?_⟩
  intro φ hφ p s x₀ q r L B hr hr₁ hL past hq anti T W V cap mass
  have lp := zero_lt_one.trans_le hL
  have wp : 0<W := mul_pos hr lp
  have tp : 0<T := mul_pos (pow_pos hr _) lp
  have old := finite_HL_child_velocity_cap φ hφ p s x₀ q r L hr hL hq cap
  have small : (r/2)^4≤r^4 := by nlinarith only [pow_nonneg hr.le 4]
  have spast : 0<s-4*(r/2)^4 := by linarith only [past,small]
  have hp := past.trans_le (sub_le_self s (by positivity))
  have smallcap (t : ℝ) (ht : t∈Icc (s-4*(r/2)^4) (s+2*T)) (x : ℝ) (hx : x∈Icc (x₀-W-8*(r/2)) (x₀+W+8*(r/2))) :
      |V t x|≤((r/2)^3)⁻¹ := (old t ht x hx).trans (by
        have h : ((r/2)^3)⁻¹=8*(r^3)⁻¹ := by field_simp [hr.ne']; norm_num
        rw [h]; linarith only [show 0≤(r^3)⁻¹ by positivity])
  have j := jets φ hφ (p+q) s (r:=r/2) (half_pos hr) (by nlinarith only [sq_nonneg r,hr₁]) spast smallcap
  let U := finiteProtectedHLSlowVelocity φ hφ (p+q) s x₀ r L
  let Z := fun t => s+r^4*(L*t)
  let Y := fun y => x₀+r*(L*y)
  have time (t : ℝ) (ht : t∈Icc (0:ℝ) 2) : Z t∈Icc s (s+2*T) := by
    have H := mul_le_mul_of_nonneg_left ht.2 tp.le
    have I := mul_nonneg tp.le ht.1
    dsimp only [T] at I H; dsimp only [Z,T]; constructor <;> nlinarith only [H,I]
  have space (y : ℝ) (hy : y∈Icc (-1:ℝ) 1) : Y y∈Icc (x₀-W) (x₀+W) := by
    have D := mul_le_mul_of_nonneg_left hy.2 wp.le
    have E := mul_le_mul_of_nonneg_left hy.1 wp.le
    dsimp only [W] at D E; dsimp only [Y,W]; constructor <;> nlinarith only [D,E]
  have caps (t : ℝ) (ht : t∈Icc (0:ℝ) 2) (y : ℝ) (hy : y∈Icc (-1:ℝ) 1) :
      |U t y|≤2 ∧ |deriv (U t) y|≤16*J*L := by
    have ht' := time t ht
    have hy' := space y hy
    have A := old (Z t) ⟨(sub_le_self _ (by positivity)).trans ht'.1,ht'.2⟩ (Y y)
      ⟨by linarith only [hy'.1,hr],by linarith only [hy'.2,hr]⟩
    constructor
    · change |r^3*V (Z t) (Y y)|≤2
      rw [abs_mul,abs_of_pos (pow_pos hr 3)]
      exact (mul_le_mul_of_nonneg_left A (pow_nonneg hr.le 3)).trans (by field_simp [hr.ne']; norm_num)
    · let N := physicalKSNormalizedVelocity φ hφ (p+q) s x₀ r (L*t)
      have pos : 0<Z t := hp.trans_le ht'.1
      have hc : ContDiff ℝ 4 N := physicalKSNormalizedVelocity_space_smooth φ hφ pos
      have scale := congrFun (iteratedDeriv_comp_const_mul (hc.of_le (show (1:ℕ∞ω)≤4 by norm_num)) L) y
      change iteratedDeriv 1 (U t) y=L^1*iteratedDeriv 1 N (L*y) at scale
      have H := physicalKS_normalized_positive_jet_scaling φ hφ (p:=p+q) (x₀:=x₀) pos 1 (by decide) (by decide) (L*y)
      have G := j (Z t) ht' (Y y) hy' 1 ⟨by decide,by decide⟩
      change iteratedDeriv 1 N (L*y)=r^4*iteratedDeriv 1 (physicalKSHeightSlope φ hφ (Z t)) (Y y+(p+q)*(Z t-s)) at H
      rw [H,pow_one,iteratedDeriv_one] at scale
      rw [scale,abs_mul,abs_of_pos lp,abs_mul,abs_of_pos (pow_pos hr 4)]
      have bound := mul_le_mul_of_nonneg_left G (pow_nonneg hr.le 4)
      have const : r^4*(J/(r/2)^(1+3))=16*J := by field_simp [hr.ne']; ring
      rw [const] at bound
      exact (mul_le_mul_of_nonneg_left bound lp.le).trans_eq (mul_comm ..)
  have frame (t y : ℝ) : (U t y)^2=r^6*(V (s+T*t) (x₀+W*y))^2 := by
    change (r^3*V (s+r^4*(L*t)) (x₀+r*(L*y)))^2=_
    rw [show r^4*(L*t)=T*t by dsimp [T]; ring,show r*(L*y)=W*y by dsimp [W]; ring]; ring
  have jac := finite_HL_box_scale (fun t x => (V t x)^2) s x₀ T W 0 2 (-1) 1 (r^6) tp.ne' wp.ne'
  simp only [mul_zero,add_zero,mul_neg_one,mul_one,←sub_eq_add_neg,show T*2=2*T by ring] at jac
  have clean : r^6*W⁻¹*T⁻¹*(L^2/r)=1 := by dsimp [W,T]; field_simp [hr.ne',lp.ne']
  have m : (∫ t in (0:ℝ)..2,∫ y in (-1:ℝ)..1,(U t y)^2)≤B*L^(-(6/25:ℝ)) := by
    simp only [frame,jac]
    have H := mul_le_mul_of_nonneg_left mass (show 0≤r^6*W⁻¹*T⁻¹ by positivity)
    apply H.trans_eq
    calc
      _ = (r^6*W⁻¹*T⁻¹*(L^2/r))*(B*L^(-(6/25:ℝ))) := by ring
      _ = _ := by rw [clean,one_mul]
  have R := terminal φ hφ (p+q) s x₀ r L (16*J) B hL hp hr₁ (by linarith only [j1]) anti caps m
  change (∫ y in (-(1/2):ℝ)..1/2,(U 2 y)^2)≤_ at R
  simp only [frame,intervalIntegral.integral_const_mul,show T*2=2*T by ring] at R
  have scale := intervalIntegral.integral_comp_add_mul (fun x => (V (s+2*T) x)^2) (a:=(-(1/2):ℝ)) (b:=1/2) wp.ne' x₀
  rw [scale,smul_eq_mul,show x₀+W* -(1/2)=x₀-W/2 by ring,show x₀+W*(1/2)=x₀+W/2 by ring] at R
  have lc : L*(r^6*W⁻¹)=r^5 := by dsimp [W]; field_simp [hr.ne',lp.ne']
  have rate : L*L^(-(6/25:ℝ))=L^(19/25:ℝ) := by
    rw [mul_comm,←Real.rpow_add_one lp.ne']; norm_num
  let I := ∫ x in x₀-W/2..x₀+W/2,(V (s+2*T) x)^2
  calc
    r^5*I = L*(r^6*(W⁻¹*I)) := by rw [←lc]; ring
    _ ≤ L*(32*C*(2*B+12*(16*J)^2)*L^(-(6/25:ℝ))) := mul_le_mul_of_nonneg_left R lp.le
    _ = _ := by rw [←rate]; ring
end KS.Stability
