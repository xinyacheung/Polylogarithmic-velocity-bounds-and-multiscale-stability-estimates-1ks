import KS.Stability.Estimates.TransportedShellDistance
import KS.Stability.Clamped.ReverseMotherShell
import KS.Stability.Estimates.ShellCutoffInCell
import KS.Stability.Estimates.MixedWallEmbedding
open Set Filter MeasureTheory
namespace KS.Stability
theorem shell_support_from_interior (lc d lm m : ℝ) (hd : 0<d) (q : C(ℝ,ℝ))
    (h : ∀ z,z ∉ Ioo (0:ℝ) 1 → q z=0) : MixedWallSupport lc d lm m q := by
  intro x _ hx
  apply h
  intro hz
  have a := (lt_div_iff₀ hd).mp hz.1
  have b := (div_lt_iff₀ hd).mp hz.2
  exact hx ⟨by linarith only [a],by linarith only [b]⟩
/-- Fixed offsets are chosen at the terminal receiver; both signs are
transported along the actual mother. The same offsets control the shell. -/
theorem shell_tilt_geometry (lc lm vc vm d m T o w k : ℝ)
    (hd : 0<d) (hm : 0<m) (hw : 0<w) (hk : 0≤k) (budget : |vc-vm| *T≤d*w/4) :
    let a := lc+vc*T+d*o-(lm+vm*T)
    let L := normalizedAffineTilt (k*m) (k*(a+d*w/2))
    let R := normalizedAffineTilt (-(k*m)) (k*(-a+d*w/2))
    let u := fun r z => (lc+vc*r+d*z-(lm+vm*r))/m
    (∀ r ∈ Icc 0 T,∀ z,w≤ |z-o| → k*(d*w/4)≤L (u r z) ∨ k*(d*w/4)≤R (u r z)) ∧
    ∀ z,|z-o|≤w/2 → Real.exp (L (u T z))≤1 ∧ Real.exp (R (u T z))≤1 := by
  intro a L R u
  have hL (r z : ℝ) : L (u r z)=k*(m*u r z-(a+d*w/2)) := by change k*m*u r z-k*(a+d*w/2)=_; ring
  have hR (r z : ℝ) : R (u r z)=k*((a-d*w/2)-m*u r z) := by change -(k*m)*u r z-k*(-a+d*w/2)=_; ring
  constructor
  · intro r hr z hz
    rw [hL,hR]
    exact (transported_shell_distance lc lm vc vm d m T r o w z hd hm hw hr budget hz).imp
      (fun h => mul_le_mul_of_nonneg_left h hk) (fun h => mul_le_mul_of_nonneg_left h hk)
  · intro z hz
    rw [hL,hR]
    exact terminal_receiver_tilts lc lm vc vm d m T o w z k hd hm hk hz
end KS.Stability