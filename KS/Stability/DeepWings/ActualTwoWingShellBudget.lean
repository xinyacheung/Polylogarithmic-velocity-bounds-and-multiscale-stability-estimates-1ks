import KS.Stability.DeepWings.ActualShellPayment

open Set MeasureTheory SchwartzMap
open scoped ContDiff
namespace KS.Stability

/-- Two actual wing variances pay the transport shell of one moving relative
energy. The fit error is required only on the derivative support of the
unchanged relative-energy cutoff. -/
theorem actual_deep_wing_two_variances_pay_shell (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {t l r : ℝ} (tp : 0<t) (lr : l≤r)
    (χ S ζL ζR : ℝ→ℝ) (sL sR speed : ℝ) {B C E L : ℝ}
    (Bp : 0≤B) (Cp : 0≤C) (_Ep : 0≤E) (Lp : 0≤L)
    (χc : ContDiff ℝ 1 χ) (Sc : Continuous S) (ζLc : Continuous ζL) (ζRc : Continuous ζR)
    (ζp : ∀ x∈Icc l r,0≤ζL x ∧ 0≤ζR x)
    (slope : ∀ x∈Icc l r,|deriv χ x|≤L)
    (cap : ∀ x∈Icc l r,deriv χ x≠0 →
       |S x-speed|≤B ∧ |physicalKSHeightSlope φ hφ t x-S x|≤C)
    (cover : ∀ x∈Icc l r,deriv χ x≠0 →
      (1≤ζL x ∧ |sL-S x|≤E) ∨ (1≤ζR x ∧ |sR-S x|≤E)) :
    let U := physicalKSHeightSlope φ hφ t
    let V := fun x => U x-S x
    (∫ x in l..r,deriv χ x*(V x)^2*((S x-speed)/2+V x/3))≤
      L*(B+2*C/3)*((∫ x in l..r,ζL x*(U x-sL)^2)+
        (∫ x in l..r,ζR x*(U x-sR)^2)+E^2*(∫ x in l..r,ζL x+ζR x)) := by
  intro U V
  have Uc : Continuous U := (physicalKSHeightSlope_space_contDiff_four φ hφ tp).continuous
  have Vc := Uc.sub Sc
  have Fc : Continuous (fun x => deriv χ x*(V x)^2*((S x-speed)/2+V x/3)) :=
    ((χc.continuous_deriv (by norm_num)).mul (Vc.pow 2)).mul
      (((Sc.sub continuous_const).div_const _).add (Vc.div_const _))
  let p := fun x => ζL x*(U x-sL)^2
  let q := fun x => ζR x*(U x-sR)^2
  let w := fun x => ζL x+ζR x
  have pc : Continuous p := ζLc.mul ((Uc.sub continuous_const).pow 2)
  have qc : Continuous q := ζRc.mul ((Uc.sub continuous_const).pow 2)
  have wc : Continuous w := ζLc.add ζRc
  have point (x : ℝ) (hx : x∈Icc l r) :
      deriv χ x*(V x)^2*((S x-speed)/2+V x/3)≤L*(B+2*C/3)*(p x+q x+E^2*w x) := by
    obtain ⟨hl,hr⟩ := ζp x hx
    have pp : 0≤p x := mul_nonneg hl (sq_nonneg _)
    have qp : 0≤q x := mul_nonneg hr (sq_nonneg _)
    have wp : 0≤w x := add_nonneg hl hr
    by_cases hz : deriv χ x=0
    · rw [hz,zero_mul,zero_mul]
      positivity
    obtain ⟨bs,cs⟩ := cap x hx hz
    have transport : |(S x-speed)/2+V x/3|≤B/2+C/3 := by
      refine (abs_add_le ..).trans ?_
      rw [abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by norm_num : (0:ℝ)<3)]
      exact add_le_add (div_le_div_of_nonneg_right bs (by norm_num))
        (div_le_div_of_nonneg_right cs (by norm_num))
    have wings (ζ : ℝ) (s : ℝ) (hζ : 1≤ζ) (err : |s-S x|≤E) :
        (V x)^2≤2*(ζ*(U x-s)^2+E^2*ζ) := by
      have e₂ : (s-S x)^2≤E^2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg _Ep] using err)
      have v₂ : (V x)^2≤2*((U x-s)^2+(s-S x)^2) := by
        dsimp only [V]
        nlinarith only [sq_nonneg ((U x-s)-(s-S x))]
      calc
        _ ≤ 2*((U x-s)^2+E^2) := v₂.trans (by linarith only [e₂])
        _ ≤ 2*(ζ*((U x-s)^2+E^2)) := by
          exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hζ) (by norm_num)
        _ = _ := by ring
    have subtotal : (V x)^2≤2*(p x+q x+E^2*w x) := by
      rcases cover x hx hz with ⟨h,e⟩|⟨h,e⟩
      · have hb := wings (ζL x) sL h e
        have extra : 0≤E^2*ζR x := mul_nonneg (sq_nonneg _) hr
        dsimp [p,q,w] at pp qp ⊢
        nlinarith only [hb,qp,extra]
      · have hb := wings (ζR x) sR h e
        have extra : 0≤E^2*ζL x := mul_nonneg (sq_nonneg _) hl
        dsimp [p,q,w] at pp qp ⊢
        nlinarith only [hb,pp,extra]
    calc
      _ ≤ |deriv χ x*(V x)^2*((S x-speed)/2+V x/3)| := le_abs_self _
      _ = |deriv χ x| * (V x)^2 * |(S x-speed)/2+V x/3| := by
        rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (V x))]
      _ ≤ L*(2*(p x+q x+E^2*w x))*(B/2+C/3) :=
        mul_le_mul (mul_le_mul (slope x hx) subtotal (sq_nonneg _) Lp) transport
          (abs_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∫ x in l..r,L*(B+2*C/3)*(p x+q x+E^2*w x) :=
      intervalIntegral.integral_mono_on lr (Fc.intervalIntegrable l r)
        (((pc.add qc).add (wc.const_mul _)).const_mul _ |>.intervalIntegrable l r) point
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (μ:=volume) (f:=fun x=>p x+q x) (g:=fun x=>E^2*w x) ((pc.add qc).intervalIntegrable l r)
          ((wc.const_mul _).intervalIntegrable l r),
        intervalIntegral.integral_add (μ:=volume) (f:=p) (g:=q) (pc.intervalIntegrable l r) (qc.intervalIntegrable l r),
        intervalIntegral.integral_const_mul]

end KS.Stability
