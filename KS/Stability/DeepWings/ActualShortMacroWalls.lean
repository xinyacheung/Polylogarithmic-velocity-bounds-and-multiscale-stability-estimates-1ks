import KS.Stability.DeepWings.ActualShortWingBuffers

open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- Two full-width buffers separate the smaller moving W2 wings from
the finite-height walls. The stronger projected-label margins are the
same ones used by the audited macro-window theorem. -/
theorem actual_deep_wing_short_macro_walls
    {z h V rad a b L R T : ℝ} (hp : 0<h) (vp : 0<V)
    (wide : 32*h*V≤rad) (Tp : 0≤T)
    (lo : a+(5*h+T)*V<L-V*T) (hi : R+V*T<b-(5*h+T)*V)
    (left : L≤z-4*rad-2*h*V-V*T) (right : z+4*rad+2*h*V+V*T≤R) :
    let c := a+9*h*V
    let d := b-9*h*V
    let core := Icc (z-(5/2)*rad-h*V) (z+(5/2)*rad+h*V)
    c≤d ∧ core⊆Ioo c d ∧
    Icc c d⊆Ioo (a+4*h*V) (b-4*h*V) ∧
    ∀ x∈Ioo c d,∀ y, |y-x|≤4*h*V → y∈Icc (a+4*h*V) (b-4*h*V) := by
  intro c d core
  have B : 0<h*V := mul_pos hp vp
  have Q : 0<rad := (show 0<32*(h*V) by positivity).trans_le (by linarith only [wide])
  have N : 0≤V*T := mul_nonneg vp.le Tp
  have low : c<z-(5/2)*rad-h*V := by dsimp only [c]; nlinarith only [lo,left,B,N,wide]
  have high : z+(5/2)*rad+h*V<d := by dsimp only [d]; nlinarith only [hi,right,B,N,wide]
  refine ⟨by linarith only [low,high,B,Q],?_,?_,?_⟩
  · intro x hx
    exact ⟨low.trans_le hx.1,hx.2.trans_lt high⟩
  · intro x hx
    have X := hx.1
    have Y := hx.2
    dsimp only [c,d] at X Y
    exact ⟨by nlinarith only [B,X],by nlinarith only [B,Y]⟩
  · intro x hx y hy
    obtain ⟨p,q⟩ := abs_le.mp hy
    have X := hx.1
    have Y := hx.2
    dsimp only [c,d] at X Y
    exact ⟨by nlinarith only [B,X,p],by nlinarith only [B,Y,q]⟩

end KS.Stability
