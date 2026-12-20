import KS.Stability.Estimates.OneSidedShellBound
open Set Filter MeasureTheory
namespace KS.Stability
/-- If the mother mass is paid with k⁴, relative drift up to k³ costs only k
in the bilinear shell. The first- and second-cutoff costs are physical. -/
theorem shell_physical_scale (d V k K1 K2 X Y : ℝ)
    (hd : 0<d) (_hv : 0≤V) (hk : 1≤k) (hv' : V≤k^3)
    (h1 : 0≤K1) (_h2 : 0≤K2) (hX : 0≤X) (hY : 0≤Y)
    (p p1 p2 q01 q02 q11 q21 q22 : ℝ)
    (hp : 0≤p ∧ p≤X) (hp1 : 0≤p1 ∧ p1≤d*X) (hp2 : 0≤p2 ∧ p2≤d^2*X)
    (hq01 : 0≤q01 ∧ q01≤d*K1*Y/k^2) (hq02 : 0≤q02 ∧ q02≤d^2*K2*Y)
    (hq11 : 0≤q11 ∧ q11≤d^2*K1*Y) (hq21 : 0≤q21 ∧ q21≤d^3*K1*Y)
    (hq22 : 0≤q22 ∧ q22≤d^4*K2*Y) :
    d⁻¹^4*(p2*(2*q11+q02))+d⁻¹^4*(2*(p1*q21)+p*q22)+d⁻¹^2*(p1*q01+p*q11)+(V/d*p)*q01 ≤
      ((6+k)*K1+2*K2)*X*Y := by
  obtain ⟨hp0,hp⟩ := hp
  obtain ⟨hp10,hp1⟩ := hp1
  obtain ⟨hp20,hp2⟩ := hp2
  obtain ⟨hq010,hq01⟩ := hq01
  obtain ⟨hq020,hq02⟩ := hq02
  obtain ⟨hq110,hq11⟩ := hq11
  obtain ⟨hq210,hq21⟩ := hq21
  obtain ⟨hq220,hq22⟩ := hq22
  have kp : 0<k := lt_of_lt_of_le zero_lt_one hk
  have Hq : q01≤d*K1*Y := hq01.trans (div_le_self (by positivity) (one_le_pow₀ hk))
  have A : d⁻¹^4*(p2*(2*q11+q02))≤(2*K1+K2)*X*Y := calc
    _ ≤ d⁻¹^4*((d^2*X)*(2*(d^2*K1*Y)+d^2*K2*Y)) := by gcongr
    _ = _ := by field_simp [hd.ne']
  have B : d⁻¹^4*(2*(p1*q21)+p*q22)≤(2*K1+K2)*X*Y := calc
    _ ≤ d⁻¹^4*(2*((d*X)*(d^3*K1*Y))+X*(d^4*K2*Y)) := by gcongr
    _ = _ := by field_simp [hd.ne']
  have C : d⁻¹^2*(p1*q01+p*q11)≤2*K1*X*Y := calc
    _ ≤ d⁻¹^2*((d*X)*(d*K1*Y)+X*(d^2*K1*Y)) := by gcongr
    _ = _ := by field_simp [hd.ne']; ring
  have D : (V/d*p)*q01≤k*K1*X*Y := calc
    _ ≤ (k^3/d*X)*(d*K1*Y/k^2) := by gcongr
    _ = _ := by field_simp [hd.ne',kp.ne']
  linarith only [A,B,C,D]
end KS.Stability
