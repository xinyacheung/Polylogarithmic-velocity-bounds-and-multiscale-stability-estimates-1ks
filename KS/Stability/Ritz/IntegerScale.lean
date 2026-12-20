import KS.Stability.ShockProfiles.ShootingIntegerBox
namespace KS.Stability.ShotIntBall
def rationalScale (a : ShotIntBall) (n q : ℤ) : ShotIntBall :=
  ⟨(n*a.mid)/q,(abs n*a.rad+q-1)/q+1⟩
theorem rationalScale_holds {a : ShotIntBall} {x : ℝ} (ha : a.Holds x) (n q : ℤ) (hq : 0<q) :
    (rationalScale a n q).Holds ((n:ℝ)*x/q) := by
  let M:=n*a.mid/q
  let R:=(abs n*a.rad+q-1)/q+1
  have E:=Int.emod_add_mul_ediv (n*a.mid) q
  have F:=Int.emod_add_mul_ediv (abs n*a.rad+q-1) q
  have l:=Int.emod_nonneg (n*a.mid) hq.ne'
  have u:=Int.emod_lt_of_pos (n*a.mid) hq
  have v:=Int.emod_lt_of_pos (abs n*a.rad+q-1) hq
  have hm : 0≤n*a.mid-q*M ∧ n*a.mid-q*M≤q := by dsimp [M];omega
  have hr : abs n*a.rad+q≤q*R := by dsimp [R];rw [Int.mul_add];omega
  have ml : (0:ℝ)≤n*(a.mid:ℝ)-q*M := by exact_mod_cast hm.1
  have mu : n*(a.mid:ℝ)-q*M≤q := by exact_mod_cast hm.2
  have rr : |(n:ℝ)| *a.rad+q≤q*(R:ℝ) := by exact_mod_cast hr
  have pos : (0:ℝ)<q := by exact_mod_cast hq
  change |(shotScale:ℝ)*x-a.mid|≤a.rad at ha
  have h:=mul_le_mul_of_nonneg_left ha (abs_nonneg (n:ℝ))
  rw [←abs_mul,abs_le] at h
  change |(shotScale:ℝ)*(n*x/q)-M|≤R
  rw [show (shotScale:ℝ)*(n*x/q)-M=(n*((shotScale:ℝ)*x)-q*M)/q by field_simp,abs_le]
  constructor
  · apply (le_div_iff₀ pos).mpr;nlinarith [h.1]
  · apply (div_le_iff₀ pos).mpr;nlinarith [h.2]

end KS.Stability.ShotIntBall
