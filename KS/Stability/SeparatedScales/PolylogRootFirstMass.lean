import KS.Stability.SeparatedScales.PolylogFirstMassFromShortHopfLax
import KS.Stability.SeparatedScales.PolylogRootShortStep
import KS.Stability.SeparatedScales.PolylogPhysicalHeightOscillation
import KS.Stability.PhysicalSpace.FlankFourthSpatialDerivative
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- The first small mass on every actual unit ball and every receiving
time after 3. The only early input is the physical slope cap on [2,4].
The comparison, rectangle, and terminal energy concern the same solution. -/
theorem actual_polylog_root_first_mass (B : ℝ) (Bp : 0≤B) :
    ∃ K : ℝ,0<K ∧ ∀ (φ : H1) (realφ : star (h1ToL2 φ)=h1ToL2 φ)
      (M T : ℝ),8≤M →
      Real.log (2+M*T)≤M^(1/32:ℝ) →
      (∀ s∈Icc (1:ℝ) T,∀ x,|physicalKSHeightSlope φ realφ s x|≤M) →
      (∀ s∈Icc (2:ℝ) 4,∀ x,|physicalKSHeightSlope φ realφ s x|≤B) →
      ∀ t∈Icc (3:ℝ) T,∀ x,
        (∫ y in x-1..x+1,(physicalKSHeightSlope φ realφ t y)^2)≤K*M^(2-1/32:ℝ) := by
  obtain ⟨C,c0,step⟩ := actual_polylog_root_short_step
  obtain ⟨A,a0,osc⟩ := polylog_physical_height_oscillation C B 20 c0 Bp (by norm_num)
  obtain ⟨D,d0,first⟩ := actual_polylog_first_half_mass_from_short_hopf_lax
  refine ⟨2*D*(1+A),by positivity,?_⟩
  intro φ realφ M T M8 log cap early t ht x
  have Mp : 0<M := by linarith
  have rStep (s : ℝ) (hs : s∈Icc (2:ℝ) (T-2/M)) (y : ℝ) :
      |physicalKSHeight φ realφ (s+2/M) y-sInf (range (fun v =>
        physicalKSHeight φ realφ s v+(y-v)^2/(2*(2/M))))|≤C*M^(7/8:ℝ) := by
    exact step φ realφ M T M8 cap s hs.1 (by linarith only [hs.2]) y
  have small := osc φ realφ M T (by linarith) log
    (fun s hs => cap s ⟨by linarith only [hs.1],hs.2⟩) early rStep
  let r := M^(-(1/3:ℝ))
  have rp : 0<r := Real.rpow_pos_of_pos Mp _
  have cube : r^3=M⁻¹ := by
    dsimp only [r]
    rw [←Real.rpow_natCast,←Real.rpow_mul Mp.le]
    norm_num [Real.rpow_neg_one]
  have rhalf : r≤1/2 := by
    have H := Real.rpow_le_rpow_of_nonpos (show (0:ℝ)<8 by norm_num) M8
      (show -(1/3:ℝ)≤0 by norm_num)
    have E : (8:ℝ)^(-(1/3:ℝ))=1/2 := by
      rw [show (8:ℝ)=(2:ℝ)^3 by norm_num,←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
      norm_num [Real.rpow_neg_one]
    exact H.trans_eq E
  let s := t-2*r^3
  have term : s+2*r^3=t := by dsimp only [s]; ring
  have r3 : 2*r^3≤1/4 := by
    have H := pow_le_pow_left₀ rp.le rhalf 3
    norm_num at H
    linarith only [H]
  have r4 : 4*r^4≤1/4 := by
    have H := pow_le_pow_left₀ rp.le rhalf 4
    norm_num at H
    linarith only [H]
  have low : 2≤s := by dsimp only [s]; linarith only [ht.1,r3]
  have past : 1≤s-4*r^4 := by linarith only [low,r4]
  have st : s≤t := sub_le_self _ (by positivity)
  have oscPower : r^(3/32:ℝ)=M^(-(1/32:ℝ)) := by
    dsimp only [r]
    rw [←Real.rpow_mul Mp.le]
    norm_num
  have hmass (x : ℝ) :
      (∫ y in x-1/2..x+1/2,(physicalKSHeightSlope φ realφ t y)^2)≤D*(1+A)*M^(2-1/32:ℝ) := by
    have osc' (y : ℝ) (hy : y∈Icc (x-10) (x+10)) (z : ℝ) (hz : z∈Icc (x-10) (x+10)) :
        r^3*|physicalKSGalileanHeight φ realφ 0 s s y-
             physicalKSGalileanHeight φ realφ 0 s s z|≤A*r^(3/32:ℝ) := by
      have dist : |y-z|≤20 := abs_le.mpr ⟨by linarith only [hy.1,hz.2],by linarith only [hy.2,hz.1]⟩
      have S := small s ⟨low,st.trans ht.2⟩ z y dist
      rwa [←sub_div,abs_div,abs_of_pos Mp,div_eq_mul_inv,mul_comm _ M⁻¹,←cube,←oscPower,
        ←show (fun w : ℝ => physicalKSGalileanHeight φ realφ 0 s s w)=physicalKSHeight φ realφ s by
          funext w
          simp [physicalKSGalileanHeight]] at S
    have R := first φ realφ s x r A rp rhalf (zero_lt_one.trans_le past) a0
      (fun τ hτ z => by
        simpa only [physicalKSGalileanVelocity,zero_mul,add_zero,sub_zero,cube,inv_inv] using
          cap τ ⟨past.trans hτ.1,(show τ≤s+2*r^3 from hτ.2).trans (term.le.trans ht.2)⟩ z) osc'
    have h6 : r^6*M^2=1 := by rw [show r^6=(r^3)^2 by ring,cube,←mul_pow,inv_mul_cancel₀ Mp.ne',one_pow]
    have ext := mul_le_mul_of_nonneg_left R (sq_nonneg M)
    rw [←mul_assoc,mul_comm (M^2) (r^6),h6,one_mul,term] at ext
    simp only [physicalKSGalileanVelocity,zero_mul,add_zero,sub_zero,oscPower] at ext
    rw [show M^2*(D*(1+A)*M^(-(1/32:ℝ)))=D*(1+A)*M^(2-1/32:ℝ) by
      rw [show M^2*(D*(1+A)*M^(-(1/32:ℝ)))=D*(1+A)*(M^2*M^(-(1/32:ℝ))) by ring,
        ←Real.rpow_natCast,←Real.rpow_add Mp]
      norm_num] at ext
    exact ext
  have Vc : Continuous (physicalKSHeightSlope φ realφ t) :=
    (physicalKSHeightSlope_space_contDiff_four φ realφ (by linarith only [ht.1])).continuous
  have L := hmass (x-1/2)
  have U := hmass (x+1/2)
  rw [show (x-1/2)-1/2=x-1 by ring,show (x-1/2)+1/2=x by ring] at L
  rw [show (x+1/2)-1/2=x by ring,show (x+1/2)+1/2=x+1 by ring] at U
  have c2 : Continuous (fun y : ℝ => (physicalKSHeightSlope φ realφ t y)^2) := Vc.pow 2
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (c2.intervalIntegrable (μ:=volume) (x-1) x) (c2.intervalIntegrable (μ:=volume) x (x+1))]
  nlinarith only [L,U]

/-- Exact first-crossing input for the physical reentry radius
k₀ = K M^(599/1500). The witness is independent of every horizon. -/
theorem actual_polylog_root_first_mass_for_reentry (B : ℝ) (Bp : 0≤B) :
    ∃ K : ℝ,0<K ∧ ∀ (φ : H1) (realφ : star (h1ToL2 φ)=h1ToL2 φ)
      (M T : ℝ),8≤M →
      Real.log (2+M*T)≤M^(1/32:ℝ) →
      (∀ s∈Icc (1:ℝ) T,∀ x,|physicalKSHeightSlope φ realφ s x|≤M) →
      (∀ s∈Icc (2:ℝ) 4,∀ x,|physicalKSHeightSlope φ realφ s x|≤B) →
      ∀ t∈Icc (7/2:ℝ) T,∀ x,
        (∫ y in x-1..x+1,(physicalKSHeightSlope φ realφ t y)^2)≤(K*M^(599/1500:ℝ))^5 := by
  obtain ⟨K,Kp,H⟩ := actual_polylog_root_first_mass B Bp
  refine ⟨max 1 K,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro φ realφ M T M8 log cap early t ht x
  have P := H φ realφ M T M8 log cap early t ⟨by linarith only [ht.1],ht.2⟩ x
  have M1 : 1≤M := by linarith only [M8]
  have Mp : 0≤M := zero_le_one.trans M1
  have K1 : 1≤max 1 K := le_max_left ..
  have K5 : K≤(max 1 K)^5 := (le_max_right ..).trans (by
    calc
      max 1 K=(max 1 K)^1 := by rw [pow_one]
      _ ≤ _ := pow_le_pow_right₀ K1 (by norm_num))
  apply P.trans
  rw [mul_pow,←Real.rpow_natCast (M^(599/1500:ℝ)) 5,←Real.rpow_mul Mp]
  exact mul_le_mul K5 (Real.rpow_le_rpow_of_exponent_le M1 (by norm_num))
    (Real.rpow_nonneg Mp _) (by positivity)

end KS.Stability
