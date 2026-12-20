import KS.Stability.Estimates.ShellTiltGeometry
open Set
namespace KS.Stability
/-- Grid cells are transported by the actual mother. The source cell may
be next to the receiver, and its location is evaluated at time zero. -/
theorem near_grid_child_geometry (x lc vc vm d w L T : ℝ) (i j : ℤ)
    (hd : 0<d) (hw : 0<w) (hL : 0<L) (hcell : 4*L≤d*w)
    (hmove : |(vc-vm)*T|≤d*w/4) (hij : (i-j).natAbs≤1) :
    let center := x+(i:ℝ)*L+L/2
    let o := (center+vm*T-(lc+vc*T))/d
    (∀ z,lc+d*z ∈ Icc (x+(j:ℝ)*L) (x+((j:ℝ)+1)*L) → |z-o|≤3*w/4) ∧
    ∀ z,lc+vc*T+d*z ∈ Icc (x+(i:ℝ)*L+vm*T) (x+((i:ℝ)+1)*L+vm*T) →
      |z-o|≤w/4 := by
  intro center o
  have E : d*o=center+vm*T-(lc+vc*T) := by dsimp [o]; field_simp [hd.ne']
  have hijI : (i - 1 ≤ j) ∧ (j ≤ i + 1) := by omega
  have h₁ : ((i:ℝ)-1)*L≤(j:ℝ)*L := mul_le_mul_of_nonneg_right (by exact_mod_cast hijI.1) hL.le
  have h₂ : (j:ℝ)*L≤((i:ℝ)+1)*L := mul_le_mul_of_nonneg_right (by exact_mod_cast hijI.2) hL.le
  have hpos := mul_pos hd hw
  obtain ⟨hl,hu⟩ := abs_le.mp hmove
  dsimp only [center] at E
  constructor
  · intro z hz
    apply abs_le.mpr
    constructor <;> apply (mul_le_mul_iff_right₀ hd).mp
    · nlinarith only [hz.1,h₁,hl,hu,hcell,E,hpos]
    · nlinarith only [hz.2,h₂,hl,hu,hcell,E,hpos]
  · intro z hz
    apply abs_le.mpr
    constructor <;> apply (mul_le_mul_iff_right₀ hd).mp
    · nlinarith only [hz.1,E,hcell,hpos]
    · nlinarith only [hz.2,E,hcell,hpos]
end KS.Stability