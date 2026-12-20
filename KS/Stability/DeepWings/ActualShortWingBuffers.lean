import KS.Stability.DeepWings.ActualAsymmetricWingCutoff

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- This particular wing cutoff preserves the original macro sample
radius. Every active location and its whole short-foot neighborhood
fit in the wing certified by the coarse isolated-side theorem. -/
theorem actual_deep_wing_asymmetric_short_buffers
    {z h V rad a b L R T : ℝ} (hp : 0<h) (vp : 0<V)
    (wide : 40*h*V≤rad) (Tp : 0≤T)
    (lo : a+(5*h+T)*V<L-V*T) (hi : R+V*T<b-(5*h+T)*V)
    (left : L≤z-(5/2)*rad-2*h*V-V*T) (right : z+(5/2)*rad+2*h*V+V*T≤R) :
    let ρ := 8*h*V
    let W := 3*rad/5
    let wingR := Icc (z+2*h*V) (z+(5/2)*rad)
    let wingL := Icc (z-(5/2)*rad) (z-2*h*V)
    let innerBox := Ioo (a+4*h*V) (b-4*h*V)
    0<ρ ∧ 0<W ∧ 2*ρ≤W ∧
    Icc rad (2*rad)⊆Icc (2*ρ) (15*W/4) ∧
    wingR⊆innerBox ∧ wingL⊆innerBox ∧
    (∀ x∈Icc (z+ρ) (z+4*W),∀ y,|y-x|≤4*h*V → y∈wingR) ∧
    (∀ x∈Icc (z-4*W) (z-ρ),∀ y,|y-x|≤4*h*V → y∈wingL) := by
  intro ρ W wingR wingL innerBox
  have B : 0<h*V := mul_pos hp vp
  have Q : 0<rad := (show 0<40*(h*V) by positivity).trans_le (by linarith only [wide])
  have N : 0≤V*T := mul_nonneg vp.le Tp
  have low : a+4*h*V<z-(5/2)*rad := by nlinarith only [lo,left,B,N]
  have high : z+(5/2)*rad<b-4*h*V := by nlinarith only [hi,right,B,N]
  refine ⟨by dsimp only [ρ]; positivity,by dsimp only [W]; positivity,
    by dsimp only [ρ,W]; nlinarith only [wide,B],?_,?_,?_,?_,?_⟩
  · intro x hx
    dsimp only [ρ,W]
    exact ⟨by nlinarith only [hx.1,wide,B],by linarith only [hx.2,Q]⟩
  · intro x hx
    exact ⟨by have A := hx.1; dsimp only [innerBox,wingR] at *; linarith only [low,A,B,Q],
      hx.2.trans_lt high⟩
  · intro x hx
    exact ⟨low.trans_le hx.1,
      by have A := hx.2; dsimp only [innerBox,wingL] at *; linarith only [high,A,B,Q]⟩
  · intro x hx y hy
    obtain ⟨u,v⟩ := abs_le.mp hy
    have hu := hx.1
    have hv := hx.2
    dsimp only [ρ,W] at hu hv
    exact ⟨by nlinarith only [hu,u,B],
      by nlinarith only [hv,v,wide,B]⟩
  · intro x hx y hy
    obtain ⟨u,v⟩ := abs_le.mp hy
    have hu := hx.1
    have hv := hx.2
    dsimp only [ρ,W] at hu hv
    exact ⟨by nlinarith only [hu,u,wide,B],
      by nlinarith only [hv,v,B]⟩

end KS.Stability
