import KS.Stability.FiniteIntervals.HLClippedActualHeight
import KS.Stability.FiniteIntervals.HLActualParentFirst
import KS.Stability.FiniteIntervals.HLBirthTwenty
open Set MeasureTheory SchwartzMap
namespace KS.Stability
/-- A single shallow parent supplies a single receiving slope over all past
births. The actual first child terminal mass uses only that parent's cap and
the explicit geometric/large-scale budgets, with no comparison premise. -/
theorem finite_HL_clipped_actual_first :
    ∃ A B C J D N : ℝ, 1≤A ∧ 1≤B ∧ 1≤C ∧ 1≤J ∧ 1≤D ∧ 1≤N ∧
      ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p epoch a b u v x₀ h r : ℝ), a≤b → u≤v → 0<h → 0<r → r≤1 → 0<a-4*r^4 →
      let H := physicalKSGalileanHeight φ hφ p epoch
      let M := (r^3)⁻¹
      let K := B/r^4+B/r^6+M^2/2
      let Δ := H b x₀-twoFootEnvelopeIn (H b) h u v x₀
      let E := (1+8*A+2*C)/(1-((2:ℝ)^((4:ℝ)⁻¹))⁻¹)
      x₀∈Ioo (u+4*h*M) (v-4*h*M) →
      (∀ t∈Icc (a-4*r^4) b,∀ z∈Icc (u-8*r) (v+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch t z|≤M) →
      ∃ q : ℝ, |q|≤M ∧ ∀ ε : ℝ, r^2≤ε → ∀ (s c L Q D₀ P : ℝ), s∈Icc a b → 1≤L →
        let W := r*L
        let T := r^4*L
        let X := fun z => c+r*z
        u≤c-11*W → c+11*W≤v → s+2*T≤b → r^2*L≤L^(-(6/25:ℝ)) →
        2*r*(20*L)≤Q → 0≤D₀ → 0≤P → a≤s-r^3*Q/ε →
        (∀ z∈Icc (-10*L) (10*L),X z∈Ioo (u+(3*Q/ε+2*Q)) (v-(3*Q/ε+2*Q)) ∧
          Δ+2*K*(b-s)+2*M*|X z-x₀|+(X z-x₀)^2/(2*h)≤D₀ ∧
          r^3*(4*D₀/Q+Q/h+|X z-x₀|/h)+(Real.log (Q/r)/Real.log 2)*((1+2*A)*ε)
            ≤ P*(20*L)^(-(6/25:ℝ))) →
        let heightCost := max 2 (2*max E P) * 20^(19/25:ℝ)
        let B₀ := 16*(6*max heightCost D+2*(rayKernelCost 3+rayKernelCost 1))
        let child := c-q*(s-epoch)
        r^5*(∫ x in child-W/2..child+W/2,(physicalKSGalileanVelocity φ hφ (p+q) epoch (s+2*T) x)^2)≤
          32*N*(2*B₀+12*(16*J)^2)*L^(19/25:ℝ) := by
  obtain ⟨A,B,C,hA,hB,hC,height⟩ := finite_HL_clipped_actual_height
  obtain ⟨N,J,D,hN,hJ,hD,finish⟩ := finite_HL_actual_parent_first
  refine ⟨A,B,C,J,D,N,hA,hB,hC,hJ,hD,hN,?_⟩
  intro φ hφ p epoch a b u v x₀ h r hab huv hh hr hr₁ past H M K Δ E xguard cap
  obtain ⟨q,hq,S⟩ := height φ hφ p epoch a b u v x₀ h r hab huv hh hr hr₁ past xguard cap
  refine ⟨q,hq,?_⟩
  intro ε hedge s c L Q D₀ P hs hL W T X left right last anti width hD₀ hP time geom heightCost B₀ child
  have lp := zero_lt_one.trans_le hL
  have wp : 0<W := mul_pos hr lp
  have heights := S ε hedge s hs c (-10*L) (10*L) (20*L) Q D₀ P (by linarith only [hL]) (by linarith) width hD₀ hP time geom
  have osc := finite_HL_birth_twenty (x₀:=c) (H s) hr hL heights
  let l := (u-c)/W
  let j := (v-c)/W
  let Y := fun z => c+r*(L*z)
  have yl : Y l=u := by dsimp [Y,l,W]; field_simp [hr.ne',lp.ne']; ring
  have yj : Y j=v := by dsimp [Y,j,W]; field_simp [hr.ne',lp.ne']; ring
  have loc (z : ℝ) : Y z=c+z*W := by dsimp [Y,W]; ring
  have r1 : r^2≤1 := by nlinarith only [mul_le_mul_of_nonneg_left hr₁ hr.le,hr₁]
  apply finish φ hφ p epoch s c q r L l j heightCost hr r1 hL (by linarith only [hs.1,past])
    ((div_le_iff₀ wp).mpr (by linarith only [left])) ((le_div_iff₀ wp).mpr (by linarith only [right])) hq anti
  · intro t ht x hx
    change x∈Icc (Y l-8*r) (Y j+8*r) at hx
    rw [yl,yj] at hx
    exact cap t ⟨by linarith only [ht.1,hs.1],ht.2.trans last⟩ x hx
  · intro z hz w hw
    have yl' : Y (-10)=c-10*W := by rw [loc]; ring
    change z∈Icc (Y (-10)) (Y 10) at hz
    change w∈Icc (Y (-10)) (Y 10) at hw
    rw [yl',loc] at hz hw
    exact osc z hz w hw
end KS.Stability
