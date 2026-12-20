import KS.Stability.VelocityBounds.HeightPath

/-! # From local velocity mass to a uniform pointwise bound for height data -/

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ENNReal Topology

namespace KS.Stability.VelocityBounds

theorem actual_polylog_root_first_mass (B : ℝ) (Bp : 0≤B) :
    ∃ K : ℝ,0<K ∧ ∀ (φ : H1) (realφ : star (h1ToL2 φ)=h1ToL2 φ)
      (M T : ℝ),8≤M →
      Real.log (2+M*T)≤M^(1/13:ℝ) →
      (∀ s∈Icc (1:ℝ) T,∀ x,|physicalKSHeightSlope φ realφ s x|≤M) →
      (∀ s∈Icc (2:ℝ) 4,∀ x,|physicalKSHeightSlope φ realφ s x|≤B) →
      ∀ t∈Icc (3:ℝ) T,∀ x,
        (∫ y in x-1..x+1,(physicalKSHeightSlope φ realφ t y)^2)≤K*M^(2-1/200:ℝ) := by
  obtain ⟨C,c0,step⟩ := actual_polylog_root_short_step
  obtain ⟨A,a0,osc⟩ := polylog_physical_height_oscillation C B 20 c0 Bp (by norm_num)
  obtain ⟨D,d0,first⟩ := actual_polylog_first_half_mass_from_short_hopf_lax
  refine ⟨2*D*(1+A),by positivity,?_⟩
  intro φ realφ M T M8 log cap early t ht x
  have Mp : 0<M := by linarith
  have rStep (s : ℝ) (hs : s∈Icc (2:ℝ) (T-2/M)) (y : ℝ) :
      |physicalKSHeight φ realφ (s+2/M) y-sInf (range (fun v =>
        physicalKSHeight φ realφ s v+(y-v)^2/(2*(2/M))))|≤C*M^(1087/1300:ℝ) := by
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
  have oscPower : r^(3/200:ℝ)=M^(-(1/200:ℝ)) := by
    dsimp only [r]
    rw [←Real.rpow_mul Mp.le]
    norm_num
  have hmass (x : ℝ) :
      (∫ y in x-1/2..x+1/2,(physicalKSHeightSlope φ realφ t y)^2)≤D*(1+A)*M^(2-1/200:ℝ) := by
    have osc' (y : ℝ) (hy : y∈Icc (x-10) (x+10)) (z : ℝ) (hz : z∈Icc (x-10) (x+10)) :
        r^3*|physicalKSGalileanHeight φ realφ 0 s s y-
             physicalKSGalileanHeight φ realφ 0 s s z|≤A*r^(3/200:ℝ) := by
      have dist : |y-z|≤20 := abs_le.mpr ⟨by linarith only [hy.1,hz.2],by linarith only [hy.2,hz.1]⟩
      have S := small s ⟨low,st.trans ht.2⟩ z y dist
      rwa [←sub_div,abs_div,abs_of_pos Mp,div_eq_mul_inv,mul_comm _ M⁻¹,←cube,←oscPower,
        ←show (fun w : ℝ => physicalKSGalileanHeight φ realφ 0 s s w)=physicalKSHeight φ realφ s by
          funext w
          simp [physicalKSGalileanHeight]] at S
    -- Rescale the oscillation coefficient in the existing local mass estimate.
    let u := r^(3/200:ℝ)
    let v := r^(3/32:ℝ)
    have vp : 0 < v := Real.rpow_pos_of_pos rp _
    have vu : v ≤ u := Real.rpow_le_rpow_of_exponent_ge rp (rhalf.trans (by norm_num)) (by norm_num)
    have up := vp.trans_le vu
    have factor : (A*u/v)*v = A*u := div_mul_cancel₀ _ vp.ne'
    have R₀ := first φ realφ s x r (A*u/v) rp rhalf (zero_lt_one.trans_le past)
      (div_nonneg (mul_nonneg a0 up.le) vp.le)
      (fun τ hτ z => by
        simpa only [physicalKSGalileanVelocity,zero_mul,add_zero,sub_zero,cube,inv_inv] using
          cap τ ⟨past.trans hτ.1,(show τ≤s+2*r^3 from hτ.2).trans (term.le.trans ht.2)⟩ z)
      (fun y hy z hz => (osc' y hy z hz).trans_eq factor.symm)
    have R := R₀.trans (show D*(1+A*u/v)*v ≤ D*(1+A)*u from
      calc
        D*(1+A*u/v)*v = D*(v + A*u) := by rw [mul_assoc, add_mul, one_mul, factor]
        _ ≤ D*(u + A*u) := mul_le_mul_of_nonneg_left (add_le_add vu le_rfl) d0.le
        _ = D*(1+A)*u := by ring)
    have h6 : r^6*M^2=1 := by rw [show r^6=(r^3)^2 by ring,cube,←mul_pow,inv_mul_cancel₀ Mp.ne',one_pow]
    have ext := mul_le_mul_of_nonneg_left R (sq_nonneg M)
    rw [←mul_assoc,mul_comm (M^2) (r^6),h6,one_mul,term] at ext
    simp only [physicalKSGalileanVelocity,zero_mul,add_zero,sub_zero] at ext
    rw [show u = M ^ (-(1/200:ℝ)) from oscPower] at ext
    rw [show M^2*(D*(1+A)*M^(-(1/200:ℝ)))=D*(1+A)*M^(2-1/200:ℝ) by
      rw [show M^2*(D*(1+A)*M^(-(1/200:ℝ)))=D*(1+A)*(M^2*M^(-(1/200:ℝ))) by ring,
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
      Real.log (2+M*T)≤M^(1/13:ℝ) →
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

/-- Absorb the logarithm of the velocity into its thirteenth root. -/
theorem actual_polylog_from_first_crossing (m : ℝ) :
    ∃ C : ℝ,1≤C ∧ ∀ M T : ℝ,1≤M → 0≤T →
      (m≤M → M^(1/13:ℝ)<Real.log (2+M*T)) →
      M≤C*(1+Real.log (2+T))^13 := by
  have limit := isLittleO_log_rpow_atTop (show (0:ℝ)<1/13 by norm_num)
  have cut : ∀ᶠ X : ℝ in atTop,Real.log X≤(1/4:ℝ)*X^(1/13:ℝ) := by
    filter_upwards [limit.def (show (0:ℝ)<1/4 by norm_num),eventually_ge_atTop (1:ℝ)] with X h h1
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg h1),Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h1) _)] at h
    exact h
  obtain ⟨N,Np⟩ := eventually_atTop.1 cut
  let m₀ := max 2 (max m N)
  let C := max m₀ (2^13:ℝ)
  have m₂ : 2≤m₀ := le_max_left ..
  have m1 : 1≤m₀ := by linarith only [m₂]
  have c1 : 1≤C := m1.trans (le_max_left ..)
  refine ⟨C,c1,?_⟩
  intro M T M1 T0 exclusive
  have ht : 1≤1+Real.log (2+T) := by linarith only [Real.log_nonneg (show 1≤2+T by linarith)]
  by_cases h : M<m₀
  · have c : M≤C := h.le.trans (le_max_left ..)
    exact c.trans (le_mul_of_one_le_right (zero_le_one.trans c1) (one_le_pow₀ ht))
  have ge₀ : m₀≤M := le_of_not_gt h
  have geM : 2≤M := m₂.trans ge₀
  have geN : N≤2+M := by linarith only [ge₀,(le_max_right m N).trans (le_max_right 2 _)]
  have gm : m≤M := ((le_max_left m N).trans (le_max_right 2 _)).trans ge₀
  have log := exclusive gm
  have bound : Real.log (2+M*T)≤Real.log (2+T)+Real.log (2+M) := by
    rw [←Real.log_mul (by linarith) (by linarith)]
    apply Real.log_le_log (by positivity)
    nlinarith only [T0,M1]
  have sub := Np (2+M) geN
  have price : (2+M)^(1/13:ℝ)≤2*M^(1/13:ℝ) := by
    calc
      _ ≤ (2*M)^(1/13:ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ ≤ _ := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by positivity : 0≤M)]
        have two : (2 : ℝ)^(1/13:ℝ)≤2 := by
          simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le
            (by norm_num : (1:ℝ)≤2) (by norm_num : (1/13:ℝ)≤1))
        exact mul_le_mul_of_nonneg_right two (Real.rpow_nonneg (by positivity) _)
  have strong : M^(1/13:ℝ)≤2*(1+Real.log (2+T)) := by
    linarith only [log,bound,sub,mul_le_mul_of_nonneg_left price (by norm_num : 0≤(1/4:ℝ))]
  have P := pow_le_pow_left₀ (Real.rpow_nonneg (zero_le_one.trans M1) _) strong 13
  rw [←Real.rpow_natCast,←Real.rpow_mul (zero_le_one.trans M1),mul_pow] at P
  norm_num [Real.rpow_one] at P
  have hC : (8192 : ℝ)≤C := by
    dsimp only [C]
    exact ((show (8192 : ℝ)=2^13 by norm_num).le).trans (le_max_right m₀ (2^13:ℝ))
  exact P.trans (mul_le_mul_of_nonneg_right hC (pow_nonneg (zero_le_one.trans ht) _))

theorem polylog_physical_first_crossing (K E m : ℝ) (kp : 0<K) :
    ∃ C : ℝ,1≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (T : ℝ),0≤T →
    (∃ A : ℝ,∀ s∈Icc 1 T,∀ z,|physicalKSHeightSlope φ hφ s z|≤A) →
    (∀ s∈Icc (1:ℝ) 4,∀ z,|physicalKSHeightSlope φ hφ s z|≤E) →
    (∀ M : ℝ,m≤M → 1≤M → Real.log (2+M*T)≤M^(1/13:ℝ) →
      (∀ s∈Icc 1 T,∀ z,|physicalKSHeightSlope φ hφ s z|≤M) →
      ∀ s∈Icc (7/2:ℝ) T,∀ z,(∫ y in z-1..z+1,(physicalKSHeightSlope φ hφ s y)^2)≤(K*M^(599/1500:ℝ))^5) →
    ∃ M : ℝ,1≤M ∧ M≤C*(1+Real.log (2+T))^13 ∧ ∀ s∈Icc 1 T,∀ z,|physicalKSHeightSlope φ hφ s z|≤M := by
  obtain ⟨N,high⟩ := eventually_atTop.1 (polylog_first_mass_to_point K kp)
  let cutoff := max (max m N) (max 4 (4*E))
  obtain ⟨C,c1,excl⟩ := actual_polylog_from_first_crossing cutoff
  refine ⟨C,c1,?_⟩
  intro φ hφ T t0 finite early first
  obtain ⟨A,cap⟩ := finite
  let S : Set ℝ := insert 0 {u | ∃ s∈Icc 1 T,∃ z, u=|physicalKSHeightSlope φ hφ s z|}
  have mem0 : 0∈S := mem_insert ..
  have bd : BddAbove S := by
    refine ⟨max 0 A,?_⟩
    rintro u (hu|⟨s,hs,z,rfl⟩)
    · exact hu ▸ le_max_left ..
    · exact (cap s hs z).trans (le_max_right ..)
  let M := 1+sSup S
  have one : 1≤M := by dsimp [M]; linarith only [le_csSup bd mem0]
  have major (s : ℝ) (hs : s∈Icc 1 T) (z : ℝ) : |physicalKSHeightSlope φ hφ s z|≤M := by
    have mem : |physicalKSHeightSlope φ hφ s z|∈S := Or.inr ⟨s,hs,z,rfl⟩
    dsimp only [M]; linarith only [le_csSup bd mem]
  refine ⟨M,one,excl M T one t0 ?_,major⟩
  intro big
  by_contra! hlog
  have mn : max m N≤M := (le_max_left ..).trans big
  have mg : max 4 (4*E)≤M := (le_max_right ..).trans big
  have rule := high M ((le_max_right ..).trans mn)
  have mass := first M ((le_max_left ..).trans mn) one hlog major
  have upper : sSup S≤M/4 := by
    apply csSup_le ⟨0,mem0⟩
    rintro u (hu|⟨s,hs,z,rfl⟩)
    · rw [hu];linarith
    · rcases le_or_gt 4 s with late|start
      · exact rule φ hφ s z late (fun t ht => major t ⟨ht.1,ht.2.trans hs.2⟩)
          (fun t ht => mass t ⟨by linarith only [ht.1,late],ht.2.trans hs.2⟩)
      · exact (early s ⟨hs.1,start.le⟩ z).trans (by linarith only [(le_max_right 4 (4*E)).trans mg])
  have big4 := (le_max_left 4 (4*E)).trans mg
  dsimp only [M] at upper big4
  linarith

theorem polylog_root_background (R : ℝ≥0)
    (first : ∀ E : ℝ,0≤E → ∃ D : ℝ,0<D ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (M T : ℝ),8≤M → Real.log (2+M*T)≤M^(1/13:ℝ) →
      (∀ s∈Icc (1:ℝ) T,∀ x,|physicalKSHeightSlope φ hφ s x|≤M) →
      (∀ s∈Icc (2:ℝ) 4,∀ x,|physicalKSHeightSlope φ hφ s x|≤E) →
      ∀ t∈Icc (7/2:ℝ) T,∀ x,(∫ y in x-1..x+1,(physicalKSHeightSlope φ hφ t y)^2)≤(D*M^(599/1500:ℝ))^5) :
    ∃ A : ℝ,0≤A ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ),‖h1D1 φ‖≤(R:ℝ) →
      ∀ δ H : ℝ≥0,0<δ → δ≤1 → ∃ M : ℝ,1≤M ∧ M≤A*(1+Real.log (2+((δ:ℝ)+H.val)))^(13:ℝ) ∧
        ∀ s∈Icc (2+(δ:ℝ)) (2+(δ:ℝ)+H.val),∀ x,|physicalKSHeightSlope φ hφ s x|≤M := by
  obtain ⟨E,ep,early⟩ := polylog_physical_strip_cap R 4 (by norm_num)
  obtain ⟨D,dp,mass⟩ := first E ep
  obtain ⟨C,c1,rule⟩ := polylog_physical_first_crossing D E 8 dp
  refine ⟨C*2^13,by positivity,?_⟩
  intro φ hφ rad δ H _ _
  let Y : ℝ := (δ:ℝ)+H.val
  let T : ℝ≥0 := 2+δ+H
  have eqT : (T:ℝ)=2+Y := by dsimp [T,Y];ring
  have yp : 0≤Y := add_nonneg δ.2 H.2
  have T1 : (1:ℝ)≤T := by rw [eqT];linarith
  obtain ⟨B,_,cap⟩ := polylog_physical_strip_cap R T (by exact_mod_cast T1)
  have init := early φ hφ rad
  obtain ⟨M,one,fee,major⟩ := rule φ hφ T T.2 ⟨B,cap φ hφ rad⟩ init (by
    intro M m8 m1 log all t ht x
    exact mass φ hφ M T m8 log all (fun s hs => init s ⟨by linarith only [hs.1],hs.2⟩) t ht x)
  refine ⟨M,one,?_,?_⟩
  · have Z : 0<2+Y := by linarith
    have lg := Real.log_le_log (show 0<2+(T:ℝ) by positivity) (show 2+(T:ℝ)≤(2+Y)^2 by rw [eqT];nlinarith only [sq_nonneg Y,yp])
    rw [Real.log_pow] at lg
    have large : 1+Real.log (2+(T:ℝ))≤2*(1+Real.log (2+Y)) := by push_cast at lg;linarith
    have pos := Real.log_nonneg (show 1≤2+(T:ℝ) by linarith only [T1])
    have h := pow_le_pow_left₀ (by linarith only [pos]) large 13
    rw [mul_pow] at h
    change M≤C*2^13*(1+Real.log (2+Y))^(13:ℝ)
    rw [show (13:ℝ)=((13:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    simpa only [mul_assoc] using fee.trans (mul_le_mul_of_nonneg_left h (zero_le_one.trans c1))
  · intro s hs
    have d0 : 0≤(δ:ℝ) := δ.2
    apply major s ⟨by linarith only [hs.1,d0],?_⟩
    rw [eqT]; dsimp only [Y];linarith only [hs.2]

/-- Pointwise velocity estimate for real H¹ height data, uniform on
the initial slope ball. The endpoint t is chosen after the constant. -/
theorem physical_slope_pointwise_after_two (R : ℝ≥0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ),
      ‖h1D1 φ‖ ≤ (R : ℝ) → ∀ t : ℝ, 2 < t → ∀ x : ℝ,
        |physicalKSHeightSlope φ hφ t x| ≤ A * (1 + Real.log t) ^ (13 : ℝ) :=
  (polylog_root_background R actual_polylog_root_first_mass_for_reentry).elim fun A hA =>
    ⟨A, hA.1, fun φ hφ hr t ht x =>
      let δ : ℝ≥0 := ⟨min 1 (t - 2), le_of_lt (lt_min zero_lt_one (sub_pos.mpr ht))⟩
      have hδ : 0 < δ := lt_min zero_lt_one (sub_pos.mpr ht)
      have hδ₁ : δ ≤ 1 := min_le_left (1 : ℝ) (t - 2)
      have hs : 2 + (δ : ℝ) ≤ t := (add_comm 2 (δ : ℝ)).le.trans
        (le_sub_iff_add_le.mp (min_le_right (1 : ℝ) (t - 2)))
      let H : ℝ≥0 := ⟨t - (2 + (δ : ℝ)), sub_nonneg.mpr hs⟩
      have he : 2 + (δ : ℝ) + H.val = t := add_sub_cancel _ _
      have he' : 2 + ((δ : ℝ) + H.val) = t := (add_assoc _ _ _).symm.trans he
      (hA.2 φ hφ hr δ H hδ hδ₁).elim fun _ hM =>
        (hM.2.2 t ⟨hs, he.ge⟩ x).trans (hM.2.1.trans_eq
          (congrArg (fun s : ℝ => A * (1 + Real.log s) ^ (13 : ℝ)) he'))⟩

end KS.Stability.VelocityBounds
