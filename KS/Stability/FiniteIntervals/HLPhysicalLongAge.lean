import KS.Stability.FiniteIntervals.HLPhysicalGauge
import KS.Stability.FiniteIntervals.HLPhysicalUpper
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Target-centered normalization on an arbitrary fixed parent frame.
The finite birth interval is exactly the original physical one. -/
theorem finite_HL_physical_long_age (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (p epoch a b u v x r : ℝ) (ha : 0<a) (hr : 0<r) (hr₁ : r≤1) (long : 2*r^4≤b-a)
    (hx : x∈Ioo (u+3*(b-a)/r^3) (v-3*(b-a)/r^3))
    (cap : ∀ t∈Icc a b,∀ z∈Icc u v,|physicalKSGalileanVelocity φ hφ p epoch t z|≤(r^3)⁻¹) :
    let H := physicalKSGalileanHeight φ hφ p epoch
    H b x-finiteProtectedHLValue (H a) u v (b-a) x≤
      2*(1+rayKernelCost 3+rayKernelCost 1)*Real.sqrt (b-a)/r^4 := by
  intro H
  let L := (b-a)/(2*r^4)
  have L1 : 1≤L := (le_div_iff₀ (by positivity)).mpr (by simpa using long)
  have Lp := zero_lt_one.trans_le L1
  let width := r*L
  have wp : 0<width := mul_pos hr Lp
  let l := (u-x)/width
  let h := (v-x)/width
  let shift := p*(a-epoch)
  have age := (show 0<2*r^4 by positivity).trans_le long
  have time : r^4*(L*2)=b-a := by dsimp [L]; field_simp [hr.ne']
  have ratio : (b-a)/r^3=2*width := by dsimp [width,L]; field_simp [hr.ne']
  have margin : (0:ℝ)∈Ioo (l+4*1+1) (h-4*1-1) := by
    obtain ⟨hl,hu⟩ := hx
    rw [mul_div_assoc,ratio] at hl hu
    have left : l < -5 := (div_lt_iff₀ wp).mpr (by linarith only [hl,wp])
    have right : 5<h := (lt_div_iff₀ wp).mpr (by linarith only [hu,wp])
    constructor <;> linarith
  have lId : shift+x+r*(L*l)=shift+u := by dsimp [l,width]; field_simp [hr.ne',Lp.ne']; ring
  have hId : shift+x+r*(L*h)=shift+v := by dsimp [h,width]; field_simp [hr.ne',Lp.ne']; ring
  have lc (t w : ℝ) (ht : t∈Icc (0:ℝ) 2) (hw : w∈Icc l h) :
      |r^3*physicalKSGalileanVelocity φ hφ p a (a+r^4*(L*t)) (shift+x+r*(L*w))|≤1 := by
    let T := a+r^4*(L*t)
    have hT : T∈Icc a b := by
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hr.le _) (mul_nonneg Lp.le ht.1))
      · have d := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht.2 Lp.le) (pow_nonneg hr.le 4)
        linarith only [d,time]
    have hW : x+r*(L*w)∈Icc u v := by
      have f := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw.1 Lp.le) hr.le
      have g := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw.2 Lp.le) hr.le
      constructor <;> linarith only [f,g,lId,hId]
    have same : physicalKSGalileanVelocity φ hφ p a T (shift+x+r*(L*w))=
        physicalKSGalileanVelocity φ hφ p epoch T (x+r*(L*w)) := by
      unfold physicalKSGalileanVelocity shift; congr 2; ring
    change |r^3*physicalKSGalileanVelocity φ hφ p a T (shift+x+r*(L*w))|≤1
    rw [abs_mul,abs_of_pos (pow_pos hr _),same]
    exact (mul_le_mul_of_nonneg_left (cap T hT _ hW) (pow_nonneg hr.le _)).trans (by rw [mul_inv_cancel₀ (pow_ne_zero _ hr.ne')])
  have P := finite_HL_physical_upper φ hφ p a (shift+x) r L l h 0 1 hr hr₁ L1 ha zero_le_one margin
    (fun t ht w hw => lc t w ht hw)
  have stop : a+(b-a)=b := by ring
  simp only [mul_zero,add_zero,lId,hId,time,stop,mul_one] at P
  have uv : u≤v := by
    have d : 0≤3*(b-a)/r^3 := by positivity
    linarith only [hx.1,hx.2,d]
  have Q := finite_HL_defect_epoch φ hφ p epoch a (b-a) u v x ha age uv
  dsimp only at Q
  rw [stop] at Q
  rw [Q]
  have rootL := Real.sq_sqrt Lp.le
  have rootAge := Real.sq_sqrt age.le
  have size : Real.sqrt L*r^2 ≤ Real.sqrt (b-a) := by
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,rootL,rootAge,←time]; nlinarith only [mul_nonneg Lp.le (pow_nonneg hr.le 4)]
  have cost (j : ℕ) : 0≤rayKernelCost j :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => abs_nonneg _)
  let K := 2*(1+rayKernelCost 3+rayKernelCost 1)
  have kn : 0≤K := by dsimp [K]; linarith only [cost 3,cost 1]
  apply P.trans
  change K*Real.sqrt L/r^2≤K*Real.sqrt (b-a)/r^4
  rw [show r^4=r^2*r^2 by ring, ←div_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg r)
  apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left size kn
end KS.Stability