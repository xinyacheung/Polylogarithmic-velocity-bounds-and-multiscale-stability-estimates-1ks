import KS.Stability.FiniteIntervals.HLPhysicalFirstSlice
import KS.Stability.FiniteIntervals.HLParentEpochData
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
/-- The first true terminal slice, with every birth and cap measured in
one pre-existing parent epoch. The child center records the exact translation. -/
theorem finite_HL_parent_first_slice :
    ∃ C J : ℝ, 1≤C ∧ 1≤J ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p epoch s x₀ q r L l h A : ℝ), 0<r → r^2≤1 → 1≤L → 0<s-4*r^4 →
      l≤ -10 → 10≤h → |q|≤(r^3)⁻¹ → 0≤A → r^2*L≤L^(-(6/25:ℝ)) →
      let T := r^4*L
      let W := r*L
      let X := fun y => x₀+r*(L*y)
      let H := physicalKSGalileanHeight φ hφ p epoch
      (∀ t∈Icc (s-4*r^4) (s+2*T),∀ x∈Icc (X l) (X h),|physicalKSGalileanVelocity φ hφ p epoch t x|≤(r^3)⁻¹) →
      (∀ z∈Icc (X (-10)) (X 10),∀ w∈Icc (X (-10)) (X 10),
        r^2*|H s z-H s w-q*(z-w)|≤A*L^(19/25:ℝ)) →
      (∀ z∈Icc (X (-6)) (X 6),r^2*(finiteProtectedHLValue (H s) (X l) (X h) (2*T) z-H (s+2*T) z)
        ≤A*(Real.sqrt (2*L*Real.log (2+2*L))+2*(r^2)^2*L)) →
      let B := 16*(6*A+2*(rayKernelCost 3+rayKernelCost 1))
      let child := x₀-q*(s-epoch)
      r^5*(∫ x in child-W/2..child+W/2,(physicalKSGalileanVelocity φ hφ (p+q) epoch (s+2*T) x)^2)≤
        32*C*(2*B+12*(16*J)^2)*L^(19/25:ℝ) := by
  obtain ⟨C,J,c1,j1,S⟩ := finite_HL_physical_first_slice
  refine ⟨C,J,c1,j1,?_⟩
  intro φ hφ p epoch s x₀ q r L l h A hr hr₁ hL past lo hi hq hA anti T W X H old osc lower B child
  let k := p*(s-epoch)
  let Y := fun z => (x₀+k)+r*(L*z)
  let Hs := physicalKSGalileanHeight φ hφ p s
  have lp := zero_lt_one.trans_le hL
  have tp : 0<T := mul_pos (pow_pos hr _) lp
  have xp (z : ℝ) : Y z=X z+k := by dsimp [Y,X]; ring
  have pre {u v z : ℝ} (hz : z∈Icc (Y u) (Y v)) : z-k∈Icc (X u) (X v) := by
    rw [xp,xp] at hz
    exact ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  obtain ⟨vel,heights⟩ := finite_HL_parent_epoch_data φ hφ p epoch s
  have cap (t : ℝ) (ht : t∈Icc (s-4*r^4) (s+2*T)) (z : ℝ) (hz : z∈Icc (Y l) (Y h)) :
      |physicalKSGalileanVelocity φ hφ p s t z|≤(r^3)⁻¹ := by
    have eq := vel t (z-k)
    change physicalKSGalileanVelocity φ hφ p s t (z-k+k)=_ at eq
    rw [sub_add_cancel] at eq
    rw [eq]; exact old t ht _ (pre hz)
  have ds (z : ℝ) (hz : z∈Icc (Y (-10)) (Y 10)) (w : ℝ) (hw : w∈Icc (Y (-10)) (Y 10)) :
      r^2*|Hs s z-Hs s w-q*(z-w)|≤A*L^(19/25:ℝ) := by
    have M := heights s (z-k) (w-k)
    change Hs s (z-k+k)-Hs s (w-k+k)=H s (z-k)-H s (w-k) at M
    rw [sub_add_cancel,sub_add_cancel] at M
    rw [M,show z-w=(z-k)-(w-k) by ring]
    exact osc _ (pre hz) _ (pre hw)
  have hs := past.trans_le (sub_le_self s (by positivity))
  have uv : X l≤X h := by dsimp [X]; gcongr; linarith only [lo,hi]
  have es (z : ℝ) (hz : z∈Icc (Y (-6)) (Y 6)) :
      r^2*(finiteProtectedHLValue (Hs s) (Y l) (Y h) (2*T) z-Hs (s+2*T) z)≤A*(Real.sqrt (2*L*Real.log (2+2*L))+2*(r^2)^2*L) := by
    have P := finite_HL_defect_epoch φ hφ p epoch s (2*T) (X l) (X h) (z-k) hs (by positivity) uv
    change H (s+2*T) (z-k)-finiteProtectedHLValue (H s) (X l) (X h) (2*T) (z-k)=
      Hs (s+2*T) (k+(z-k))-finiteProtectedHLValue (Hs s) (k+X l) (k+X h) (2*T) (k+(z-k)) at P
    rw [show k+(z-k)=z by ring,show k+X l=Y l by rw [xp,add_comm],show k+X h=Y h by rw [xp,add_comm]] at P
    have EQ := congrArg Neg.neg P
    simp only [neg_sub] at EQ
    rw [←EQ]
    exact lower _ (pre hz)
  have R := S φ hφ p s (x₀+k) q r L l h A hr hr₁ hL past lo hi hq hA anti cap ds es
  have I := finite_HL_child_epoch_interval φ hφ p q epoch s (s+2*T) (x₀-W/2) (x₀+W/2)
  change (∫ x in (x₀-W/2)+k..(x₀+W/2)+k,_)=(∫ x in _.._,_) at I
  rw [show (x₀-W/2)+k=x₀+k-W/2 by ring,show (x₀+W/2)+k=x₀+k+W/2 by ring,
    show (x₀-W/2)-q*(s-epoch)=child-W/2 by dsimp [child]; ring,
    show (x₀+W/2)-q*(s-epoch)=child+W/2 by dsimp [child]; ring] at I
  rw [←I]; exact R
end KS.Stability
