import KS.Stability.Localization.DissipationNatural
open Set MeasureTheory SchwartzMap
namespace KS.Stability
/-- Fixed physical orbit, arbitrary center and any history of length at
most the hyperbolic horizon. The two actual spatial cylinders stay nested. -/
theorem local_dissipation_natural_centered :
    ∃ C : ℝ,1≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch x₀ ρ c B a b M : ℝ),
    1≤B → a≤b → b-a≤B^(3/2:ℝ) → 0≤M →
    let u := physicalKSNormalizedVelocity φ hφ p epoch x₀ ρ
    (∀ t∈Icc a b,0<epoch+ρ^4*t) → (ρ^2*B^(3/4:ℝ))^2≤4 →
    (∀ t∈Icc a b,(∫ y in c-B..c+B,(u t y)^2)≤M) →
    (∫ t in a..b,∫ y in c-B/2..c+B/2,(deriv (deriv (u t)) y)^2)≤
      C*(M+B⁻¹*(∫ t in a..b,∫ y in c-B..c+B,|u t y|^3)) := by
  obtain ⟨C,c1,old⟩ := local_dissipation_natural
  refine ⟨C,c1,?_⟩
  intro φ hφ p epoch x₀ ρ c B a b M hB ab hT mp u pos anti mass
  let T := B^(3/2:ℝ)
  have bp := zero_lt_one.trans_le hB
  have tp : 0<T := Real.rpow_pos_of_pos bp _
  let v := physicalKSNormalizedVelocity φ hφ p epoch (x₀+ρ*c) ρ
  have shift (t : ℝ) : v t=(fun y => u t (c+y)) := by
    funext y; dsimp only [v,u,physicalKSNormalizedVelocity]; rw [show x₀+ρ*c+ρ*y=x₀+ρ*(c+y) by ring]
  have loc (t : ℝ) (ht : t∈Icc (a/T) (b/T)) : T*t∈Icc a b := by
    obtain ⟨lo,hi⟩ := ht
    constructor
    · simpa only [mul_comm] using (div_le_iff₀ tp).mp lo
    · simpa only [mul_comm] using (le_div_iff₀ tp).mp hi
  have changeSpace (f : ℝ→ℝ) (w : ℝ) : (∫ y in -w..w,f (c+y))=∫ y in c-w..c+w,f y := by
    simpa only [sub_eq_add_neg] using intervalIntegral.integral_comp_add_left (a:=-w) (b:=w) f c
  have m (t : ℝ) (ht : t∈Icc (a/T) (b/T)) : (∫ y in -B..B,(v (T*t) y)^2)≤M := by
    rw [shift,changeSpace (fun x => (u (T*t) x)^2)]; exact mass _ (loc t ht)
  have dis (t : ℝ) : (∫ y in -(B/2)..B/2,(iteratedDeriv 2 (v t) y)^2)=∫ y in c-B/2..c+B/2,(deriv (deriv (u t)) y)^2 := by
    rw [shift,iteratedDeriv_comp_const_add]
    simpa only [show 2=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero] using changeSpace (fun x => (iteratedDeriv 2 (u t) x)^2) (B/2)
  have cubic (t : ℝ) : (∫ y in -B..B,|v t y|^3)=∫ y in c-B..c+B,|u t y|^3 := by
    rw [shift]; exact changeSpace (fun x => |u t x|^3) B
  have P := old φ hφ p epoch (x₀+ρ*c) ρ B (a/T) (b/T) M hB (div_le_div_of_nonneg_right ab tp.le)
    (by rw [←sub_div]; exact (div_le_one tp).mpr hT) mp (fun t ht => pos _ (loc t ht)) anti m
  have left : T*(a/T)=a := by field_simp [tp.ne']
  have right : T*(b/T)=b := by field_simp [tp.ne']
  change (∫ t in T*(a/T)..T*(b/T),∫ y in -(B/2)..B/2,(iteratedDeriv 2 (v t) y)^2)≤C*(M+B⁻¹*(∫ t in T*(a/T)..T*(b/T),∫ y in -B..B,|v t y|^3)) at P
  simpa only [left,right,dis,cubic] using P
end KS.Stability