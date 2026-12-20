import KS.Stability.Reverse.JointFlankUniformErrors
import KS.Stability.PhysicalSpace.FlankFourthSpatialDerivative
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- On a bad small-age cell the full physical material derivative of
the flank weight has a speed-independent polynomial rate. -/
theorem separated_scale_receiver_mid_material {r₀ r₁ C_U : ℝ} (h₀ : 0≤r₀) (h₁ : r₀<r₁)
    (hp : 0<1-3*r₁^4/20) (up : 0≤C_U) :
    ∃ B : ℝ,0≤B ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) {t : ℝ} (_ht : 0<t)
      (x M c d speed : ℝ) (hM : 1≤M),0≤c → c≤1 → 0≤d →
      let r := M^(-1/3+d)
      let hr := Real.rpow_pos_of_pos (zero_lt_one.trans_le hM) (-1/3+d)
      let K := M^(1-c)
      let U := physicalKSHeightSlope φ hφ t
      let g := physicalTwoFlankWeight φ hφ r hr K r₀ r₁
      |U x-speed|≤M → (∀ y,r⁻¹*(x-y)∈Icc (1:ℝ) 2 → |U y-speed|≤M) →
      (∀ y,(-r)⁻¹*(x-y)∈Icc (1:ℝ) 2 → |U y-speed|≤M) →
      (∀ i, 1 ≤ i → i ≤ 4 → |iteratedDeriv i U x|≤C_U*K^(1+(i:ℝ)/3)) →
      |deriv U x/2+(deriv (fun s => g s x) t+U x*deriv (g t) x)/(2*g t x)|≤B*(M^(4/3+c-d)+K^(4/3:ℝ)) := by
  obtain ⟨B,bp,P⟩ := reverse_joint_flank_material_uniform h₀ h₁
  obtain ⟨D,dp,DI⟩ := flankReferenceProfile_positive_derivatives_bounded h₀ h₁ 1 (by norm_num)
  let lo := min (1-3*r₁^4/20) (17/20)
  have lp : 0<lo := lt_min hp (by norm_num)
  refine ⟨C_U/2+(B+2*D*C_U)/(2*lo),by positivity,?_⟩
  intro φ hφ t ht x M c d speed hM hc c1 hd r hr K U g center left right jets
  have mp := zero_lt_one.trans_le hM
  have kp : 0<K := Real.rpow_pos_of_pos mp _
  let a := physicalTwoFlankAmplitude φ hφ r hr K t x
  let m := physicalTwoFlankCenter φ hφ r hr t x
  let fp := deriv (flankReferenceProfile r₀ r₁) ((U x-m)/a)
  let wt := deriv (fun s => g s x) t
  let L := wt+U x*deriv (g t) x
  have ka : K≤a := physicalTwoFlankAmplitude_ge φ hφ r hr kp t x
  have ap := kp.trans_le ka
  have low : lo≤g t x := (physicalTwoFlankWeight_bounds φ hφ r hr K h₀ h₁ hp t x).2.1
  have wp := lp.trans_le low
  have fpb : |fp|≤D := by simpa only [iteratedDeriv_one] using DI ((U x-m)/a)
  have dU := (physicalKSHeightSlope_space_contDiff_four φ hφ ht).differentiable (by decide)
  have dg := (physicalTwoFlankWeight_space_contDiff φ hφ r hr kp r₀ r₁ ht).differentiable (by decide)
  have pm := P φ hφ ht x M c d speed hM hd center left right
  change |((iteratedDeriv 4 (g t) x+iteratedDeriv 2 (g t) x-deriv (g t*U) x-wt)-
    (iteratedDeriv 4 (g t) x+iteratedDeriv 2 (g t) x-g t x*deriv U x+fp*(iteratedDeriv 4 U x+iteratedDeriv 2 U x)/a))|≤_ at pm
  rw [((dg x).hasDerivAt.mul (dU x).hasDerivAt).deriv] at pm
  change |(_+_-(deriv (g t) x*U x+g t x*deriv U x)-wt)-(_+_-g t x*deriv U x+fp*(iteratedDeriv 4 U x+iteratedDeriv 2 U x)/a)|≤_ at pm
  let z := fp*(iteratedDeriv 4 U x+iteratedDeriv 2 U x)/a
  have bnd : |-L-z|≤B*M^(4/3+c-d) := by
    convert pm using 2;dsimp only [L,z];ring
  have K1 : 1≤K:=Real.one_le_rpow hM (sub_nonneg.mpr c1)
  have j₄ : |iteratedDeriv 4 U x|≤C_U*K^(7/3:ℝ):=by simpa only [Nat.cast_ofNat,show (1+(4:ℝ)/3)=7/3 by norm_num] using jets 4 (by decide) (by decide)
  have j₂ : |iteratedDeriv 2 U x|≤C_U*K^(7/3:ℝ):=(jets 2 (by decide) (by decide)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le K1 (by norm_num)) up)
  have zz : |z|≤2*D*C_U*K^(4/3:ℝ) := by
    dsimp only [z];rw [abs_div,abs_of_pos ap,abs_mul]
    have j:=(abs_add_le _ _).trans (add_le_add j₄ j₂)
    have h:=div_le_div_of_nonneg_right (mul_le_mul fpb j (abs_nonneg _) dp) ap.le
    apply h.trans
    have d:=div_le_div_of_nonneg_left (by positivity : 0≤D*(C_U*K^(7/3:ℝ)+C_U*K^(7/3:ℝ))) kp ka
    apply d.trans_eq
    have pk : K^(4/3:ℝ)*K=K^(7/3:ℝ):=by
      rw [show (7/3:ℝ)=4/3+1 by norm_num,Real.rpow_add kp,Real.rpow_one]
    apply (div_eq_iff kp.ne').mpr
    linear_combination -2*D*C_U*pk
  let G:=M^(4/3+c-d)+K^(4/3:ℝ)
  have zG : K^(4/3:ℝ)≤G:=le_add_of_nonneg_left (Real.rpow_nonneg mp.le _)
  have bG : M^(4/3+c-d)≤G:=le_add_of_nonneg_right (Real.rpow_nonneg kp.le _)
  have zz':=zz.trans (mul_le_mul_of_nonneg_left zG (by positivity : 0≤2*D*C_U))
  have bnd':=bnd.trans (mul_le_mul_of_nonneg_left bG bp)
  have lb : |L|≤(B+2*D*C_U)*G:=by
    have tri:=abs_add_le (-L-z) z
    rw [sub_add_cancel,abs_neg] at tri
    linarith only [tri,bnd',zz']
  have j₁ : |deriv U x|≤C_U*G:=by
    have h:=jets 1 (by decide) (by decide)
    simp only [iteratedDeriv_one,Nat.cast_one,show (1+(1:ℝ)/3)=4/3 by norm_num] at h
    exact h.trans (mul_le_mul_of_nonneg_left zG up)
  change |deriv U x/2+L/(2*g t x)|≤_
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by positivity : 0<2*g t x)]
  have b₂ := div_le_div_of_nonneg_right lb (by positivity : 0≤2*g t x)
  have b₃ := div_le_div_of_nonneg_left (by positivity : 0≤(B+2*D*C_U)*G) (by positivity : 0<2*lo)
    (mul_le_mul_of_nonneg_left low (by norm_num : (0:ℝ)≤2))
  calc
    _ ≤ C_U*G/2+(B+2*D*C_U)*G/(2*lo) := add_le_add (div_le_div_of_nonneg_right j₁ (by norm_num)) (b₂.trans b₃)
    _ = _ := by ring
end KS.Stability
