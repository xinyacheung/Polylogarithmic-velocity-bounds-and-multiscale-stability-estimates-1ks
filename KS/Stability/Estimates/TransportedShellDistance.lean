import KS.Stability.Estimates.MotherShellWeight
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Child and mother centers travel at their actual relative speed.
The terminal receiver remains separated from both lateral shells. -/
theorem transported_shell_distance (lc lm vc vm dc dm T r o w z : ℝ)
    (hc : 0<dc) (hm : 0<dm) (_hw : 0<w) (hr : r ∈ Icc 0 T)
    (budget : |vc-vm| * T≤dc*w/4) (hz : w≤ |z-o|) :
    let y := (lc+vc*r+dc*z-(lm+vm*r))/dm
    let x := lc+vc*T+dc*o-(lm+vm*T)
    dc*w/4≤dm*y-(x+dc*w/2) ∨ dc*w/4≤(x-dc*w/2)-dm*y := by
  intro y x
  have H : dm*y-x=dc*(z-o)+(vc-vm)*(r-T) := by
    dsimp [y,x]; field_simp [hm.ne']; ring
  have hErr : |(vc-vm)*(r-T)| ≤ dc*w/4 := by
    rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr hr.2)]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hr.1] : -(r-T)≤T) (abs_nonneg _)).trans budget
  obtain ⟨hl,hu⟩ := abs_le.mp hErr
  rcases le_abs.mp hz with h|h
  · left
    linarith only [H,hl,mul_le_mul_of_nonneg_left h hc.le]
  · right
    linarith only [H,hu,mul_le_mul_of_nonneg_left h hc.le]
/-- At the terminal time both unnormalized receiver tilts are at most one
on data within half the plateau width in the child reference chart. -/
theorem terminal_receiver_tilts (lc lm vc vm dc dm T o w z k : ℝ)
    (hc : 0<dc) (hm : 0<dm) (hk : 0≤k) (hz : |z-o| ≤ w/2) :
    let y := (lc+vc*T+dc*z-(lm+vm*T))/dm
    let x := lc+vc*T+dc*o-(lm+vm*T)
    Real.exp (k*(dm*y-(x+dc*w/2)))≤1 ∧ Real.exp (k*((x-dc*w/2)-dm*y))≤1 := by
  intro y x
  have he : dm*y-x=dc*(z-o) := by dsimp [y,x]; field_simp [hm.ne']; ring
  obtain ⟨h0,h1⟩ := abs_le.mp hz
  constructor <;> apply Real.exp_le_one_iff.mpr <;> apply mul_nonpos_of_nonneg_of_nonpos hk
  · linarith only [he,mul_le_mul_of_nonneg_left h1 hc.le]
  · linarith only [he,mul_le_mul_of_nonneg_left h0 hc.le]
end KS.Stability
