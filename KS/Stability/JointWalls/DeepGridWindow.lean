import KS.Stability.JointWalls.FixedDeepWindow
import KS.Stability.JointWalls.ShallowNativePair
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Uniform fractions serve both the physical shallow restart and the
deep geometry payment. A deep witness up to one radius off the grid centre
pays the entire three-radius fixed-frame receiver block. -/
theorem joint_wall_deep_grid_window (Γ : ℝ) (hg : 0≤Γ) :
    ∃ ct cx : ℝ,0<ct ∧ 0<cx ∧ 64*ct≤1 ∧ 256*cx≤1 ∧ 2064*ct≤cx ∧ 16*Γ*ct≤cx ∧
    ∀ {φ : H1} {hφ} (j : PhysicalFiniteHeightLayer φ hφ) (b G x₀ r κ α : ℝ)
      (rp : 0<r) (r1 : r^2≤1) (hk : 0≤κ),
    let V := (r^3)⁻¹
    let T := ct*j.age*V^(-κ)
    let W := cx*j.age*V^(1-κ)
    let a := b-T
    let H := physicalKSGalileanHeight φ hφ j.speed j.epoch
    1≤V → 0<a-4*r^4 → j.a≤a → b≤j.b → j.θ=V^(-2/3-α) → |G-x₀|≤W →
    x₀∈Icc (j.u+8*j.age*V) (j.v-8*j.age*V) →
    (∀ s∈Icc (a-4*r^4) b,∀ z∈Icc (j.u-8*r) (j.v+8*r),|physicalKSGalileanVelocity φ hφ j.speed j.epoch s z|≤V) →
    j.age*V^(2-κ)≤H b x₀-twoFootEnvelopeIn (H b) j.age j.u j.v x₀ →
    ∀ Y : ℝ×ℝ → ℝ,IntegrableOn (fun z=>(Y z)^2) (Icc a b ×ˢ Icc (G-3*W) (G+3*W)) →
      (V^(4/3-α-2*κ)/64)*(∫ z in Icc a b ×ˢ Icc (G-3*W) (G+3*W),(Y z)^2) ≤
      ∫ z in Icc a b ×ˢ Icc (G-3*W) (G+3*W),j.θ/2*j.observedGeometry 0 0 z.1 (z.2+j.speed*(z.1-j.epoch))*(Y z)^2 := by
  obtain ⟨B,hB,pay⟩ := joint_wall_fixed_deep_window
  let C := 2*B+1/2
  have Cpos : 0<C := by dsimp only [C];linarith only [hB]
  obtain ⟨ct,cx,tp,xp,tiny,small,age,ratio⟩ := joint_wall_shallow_grid_constants (max Γ C) (hg.trans (le_max_left ..))
  have Cq := mul_le_mul_of_nonneg_right (le_max_right Γ C) tp.le
  have Gq := mul_le_mul_of_nonneg_right (le_max_left Γ C) tp.le
  refine ⟨ct,cx,tp,xp,tiny,small,age,by linarith only [Gq,ratio],?_⟩
  intro φ hφ j b G x₀ r κ α rp r1 hk V T W a H v1 early ja jb θ off anchor cap deep Y iY
  have vp := zero_lt_one.trans_le v1
  have Apos := j.hAge
  have pt := Real.rpow_pos_of_pos vp (-κ)
  have px := Real.rpow_pos_of_pos vp (1-κ)
  have Tpos : 0<T := mul_pos (mul_pos tp Apos) pt
  have wp : 0<W := mul_pos (mul_pos xp Apos) px
  have time : b-a≤j.age*V^(-κ)/(8*C) := by
    have coeff : ct*(8*C)≤1 := by nlinarith only [ratio,Cq,small,xp, mul_pos Cpos tp]
    apply (le_div_iff₀ (mul_pos (by norm_num) Cpos)).mpr
    have spent := mul_le_mul_of_nonneg_right coeff (mul_pos Apos pt).le
    dsimp only [a,T]
    nlinarith only [spent]
  have side : 4*W≤j.age*V^(1-κ)/8 := by
    have cf : 32*cx≤1 := by linarith only [small,xp]
    have spent := mul_le_mul_of_nonneg_right cf (mul_pos Apos px).le
    dsimp only [W]
    nlinarith only [spent]
  have vx : V^(1-κ)≤V := (Real.rpow_le_rpow_of_exponent_le v1 (sub_le_self 1 hk)).trans_eq (Real.rpow_one _)
  have guard : 4*W≤4*j.age*V := by
    nlinarith only [side,mul_le_mul_of_nonneg_left vx Apos.le,mul_pos Apos vp]
  have reach (x : ℝ) (hx : x∈Icc (G-3*W) (G+3*W)) : |x-x₀|≤4*W := by
    have dG := abs_le.mp off
    exact abs_le.mpr ⟨by linarith only [hx.1,dG.1],by linarith only [hx.2,dG.2]⟩
  have inner : Icc (G-3*W) (G+3*W)⊆Icc (j.u+4*j.age*V) (j.v-4*j.age*V) := by
    intro x hx
    have dist := abs_le.mp (reach x hx)
    exact ⟨by linarith only [dist.1,guard,anchor.1],by linarith only [dist.2,guard,anchor.2]⟩
  have center : x₀∈Icc (j.u+4*j.age*V) (j.v-4*j.age*V) := by
    constructor <;> nlinarith only [anchor.1,anchor.2,mul_pos Apos vp]
  exact pay j a b (G-3*W) (G+3*W) x₀ r (4*W) κ α (sub_le_self _ Tpos.le) ja jb rp r1 early θ center inner reach cap deep time side Y iY
end KS.Stability