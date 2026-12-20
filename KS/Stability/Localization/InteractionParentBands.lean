import KS.Stability.Localization.InteractionActualCoreBands
import KS.Stability.Localization.InteractionFixedCover
open Set MeasureTheory SchwartzMap
namespace KS.Stability
/-- Fixed physical parent budget for the full band norm. Each support,
translated support and local bending/mass payment is covered by radius-B
old spatial cylinders. Centers are fixed throughout the actual history. -/
theorem local_interaction_parent_bands :
    ∃ C : ℝ,1≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch x₀ r a b c B D K : ℝ),
    a≤b → 1≤B → b-a≤B^(3/2:ℝ) → r^2*(2*B)^(3/4:ℝ)≤1 → 0≤D → 0≤K →
    (∀ t∈Icc a b,0<epoch+r^4*t) → ∀ (I : Finset ℤ) (bands : ℤ→Set ℝ),(∀ i,(bands i).Nonempty) →
    (∀ i∈I,∀ ℓ∈bands i,((Real.sqrt 2)^i)^2≤ℓ ∧ ℓ≤2*((Real.sqrt 2)^i)^2 ∧ 0<ℓ ∧ ℓ≤B/8) →
    let u := physicalKSNormalizedVelocity φ hφ p epoch x₀ r
    let J := fun ℓ => (∫ t in a..b,∫ x in c-B..c+B,(u t (x+ℓ)-u t x)^4)/Real.sqrt ℓ
    (∀ t∈Icc a b,∀ z,|z-c|≤11*B → (∫ x in z-B..z+B,(u t x)^2)≤1) →
    (∀ z,|z-c|≤11*B → (∫ t in a..b,∫ x in z-B..z+B,(deriv (deriv (u t)) x)^2)≤D) →
    (∀ z,|z-c|≤3*B → B⁻¹*(∫ t in a..b,∫ x in z-B..z+B,|u t x|^3)≤K) →
    Real.sqrt (∑ i∈I,sSup ((fun ℓ => (J ℓ)^2) '' bands i))≤C*(1+D+K) := by
  obtain ⟨C,c1,old⟩ := local_interaction_actual_corebands
  refine ⟨12*C,by linarith only [c1],?_⟩
  intro φ hφ p epoch x₀ r a b c B D K ab hb hist anti dp kp pos I bands ne inside u J mass diss cubic
  have bp := zero_lt_one.trans_le hb
  let center := fun (n i : ℕ) => c-(n:ℝ)*B+(2*(i:ℝ)+1)*B
  have loc (n i : ℕ) (hi : i<n) : |center n i-c|≤((n:ℝ)-1)*B := by
    have H : (i:ℝ)+1≤(n:ℝ) := by exact_mod_cast hi
    have i0 : 0≤(i:ℝ) := by positivity
    dsimp only [center]; apply abs_le.mpr; constructor <;> nlinarith only [mul_le_mul_of_nonneg_right H bp.le,mul_nonneg i0 bp.le]
  have tmp (t : ℝ) (ht : t∈Icc a b) : ContDiff ℝ 4 (u t) := physicalKSNormalizedVelocity_space_smooth φ hφ (pos t ht)
  have moments (t : ℝ) (ht : t∈Icc a b) : (∫ x in c-12*B..c+12*B,(u t x)^2)≤16 := by
    have H := local_fixed_cover (c:=c) (B:=B) 12 (fun x => (u t x)^2) ((tmp t ht).continuous.pow 2)
    norm_num only [Nat.cast_ofNat] at H
    apply H.le.trans
    have each (i : ℕ) (hi : i∈Finset.range 12) := mass t ht (center 12 i) (by simpa only [Nat.cast_ofNat,show (12:ℝ)-1=11 by norm_num] using loc 12 i (Finset.mem_range.mp hi))
    exact (Finset.sum_le_sum each).trans (by norm_num)
  have scale : finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r 1=u := by
    funext t x; simp only [u,finiteProtectedHLSlowVelocity,one_mul]
  have jet (n : ℕ) (hn : n≤4) (l h : ℝ) : ContinuousOn (fun z : ℝ×ℝ => iteratedDeriv n (u z.1) z.2) (Icc a b ×ˢ Icc l h) := by
    have H := finite_HL_joint_slow_jet φ hφ (p:=p) (x₀:=x₀) (L:=1) (r:=r) (l:=l) (h:=h)
      (fun t ht => by simpa only [one_mul] using pos t ht) n hn
    simpa only [scale] using H
  let v := fun t x => (deriv (deriv (u t)) x)^2
  have cv (l h : ℝ) : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ Icc l h) := by
    apply ((jet 2 (by decide) l h).pow 2).congr
    intro z _
    change (deriv (deriv (u z.1)) z.2)^2=(iteratedDeriv 2 (u z.1) z.2)^2
    simp only [show 2=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero]
  have ds (t : ℝ) (ht : t∈Icc a b) : Continuous (v t) := by
    have d2 : Continuous (deriv (deriv (u t))) := by simpa only [show 2=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero] using (tmp t ht).continuous_iteratedDeriv 2 (by norm_num)
    exact (continuous_pow 2).comp d2
  have wideD := local_fixed_cover_spacetime (c:=c) bp ab 12 v ds cv (fun i hi =>
    diss (center 12 i) (by simpa only [Nat.cast_ofNat,show (12:ℝ)-1=11 by norm_num] using loc 12 i hi))
  let k := fun t x => |u t x|^3
  have ck (l h : ℝ) : ContinuousOn (Function.uncurry k) (Icc a b ×ˢ Icc l h) := by
    have c0 : ContinuousOn (fun z : ℝ×ℝ => u z.1 z.2) (Icc a b ×ˢ Icc l h) := by simpa only [iteratedDeriv_zero] using jet 0 (by decide) l h
    apply (c0.abs.pow 3).congr; intro z _; rfl
  have wideK := local_fixed_cover_spacetime (c:=c) bp ab 4 k (fun t ht => (tmp t ht).continuous.abs.pow 3) ck (M:=B*K) (fun i hi => by
    have K' := cubic (center 4 i) (by simpa only [Nat.cast_ofNat,show (4:ℝ)-1=3 by norm_num] using loc 4 i hi)
    have H := mul_le_mul_of_nonneg_left K' bp.le
    rwa [←mul_assoc,mul_inv_cancel₀ bp.ne',one_mul] at H)
  norm_num only [Nat.cast_ofNat] at wideD wideK
  have Kpaid : (2*B)⁻¹*(∫ t in a..b,∫ x in c-4*B..c+4*B,k t x)≤2*K := by
    apply (mul_le_mul_of_nonneg_left wideK (by positivity : 0≤(2*B)⁻¹)).trans_eq
    field_simp [bp.ne']; ring
  have short := hist.trans (Real.rpow_le_rpow bp.le (by linarith only [bp] : B≤2*B) (by norm_num : (0:ℝ)≤3/2))
  have H := old φ hφ p epoch x₀ r a b c (2*B) (12*D) (2*K) ab (by linarith only [hb]) short anti (by positivity) (by positivity) pos I bands ne
    (fun i hi z hz => by obtain ⟨A,B',Z,S⟩ := inside i hi z hz; exact ⟨A,B',Z,by linarith only [S,bp]⟩)
  simp only [show (2*B)/2=B by ring,show 6*(2*B)=12*B by ring,show 2*(2*B)=4*B by ring] at H
  apply (H moments wideD Kpaid).trans
  have nc := zero_le_one.trans c1
  nlinarith only [mul_nonneg nc kp,nc]
end KS.Stability
