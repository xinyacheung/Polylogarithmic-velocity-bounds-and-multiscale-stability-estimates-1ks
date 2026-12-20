import KS.Stability.SeparatedScales.ReceiverLocalLabels
import KS.Stability.SeparatedScales.ReceiverPressure
open Set
namespace KS.Stability

/-- On the fixed physical grid, the terminal-window trajectory bound gives
the localized count for every point, including both endpoints of the
observation time interval. -/
theorem separated_scale_receiver_patch_card {V h T c o L R : ℝ} (V1 : 1≤V)
    (hp : 0<h) (LR : L≤R) :
    let T₀:=h*V^((1/2:ℝ)/3000)
    let rad:=h*V*V^((1/2:ℝ)/6000)
    let step:=T₀*V^(1-(1/2:ℝ)/6000)
    let I:=Finset.Icc ⌈(L-o)/step⌉ ⌊(R-o)/step⌋
    let J:=I ∩ Finset.Icc ⌈((c-10*V*T₀)-o)/step⌉ ⌊((c+10*V*T₀)-o)/step⌋
    T∈Icc T₀ (2*T₀) → ∀ Y : ℤ→ℝ→ℝ,
    (∀ i : ℤ,o+(i:ℝ)*step∈Icc L R → Y i 0=o+(i:ℝ)*step ∧
      ∀ τ∈Icc 0 (2*T₀),∀ u∈Icc 0 (2*T₀),|Y i τ-Y i u|≤V*|τ-u|) →
    (J.card:ℝ)≤21*V^(1/12000:ℝ) ∧
    ∀ z,|z-c|≤V*T₀ → ∀ i∈I,|Y i T-z|≤h*V → i∈J ∧
      I.filter (fun k=>Y k T=Y i T)=J.filter (fun k=>Y k T=Y i T) ∧
      ∀ k∈I,|Y k T-Y i T|≤4*rad+2*h*V → k∈J := by
  intro T₀ rad step I J hT Y grid
  have vp:=zero_lt_one.trans_le V1
  have Tp : 0<T₀:=mul_pos hp (Real.rpow_pos_of_pos vp _)
  have hs : h≤T₀:=le_mul_of_one_le_right hp.le (Real.one_le_rpow V1 (by norm_num))
  have radb : rad≤V*T₀ := by
    have le:=Real.rpow_le_rpow_of_exponent_le V1 (show (1/2:ℝ)/6000≤(1/2)/3000 by norm_num)
    have m:=mul_le_mul_of_nonneg_left le (mul_nonneg hp.le vp.le)
    dsimp only [T₀,rad];nlinarith only [m]
  have sp : 0<step:=mul_pos Tp (Real.rpow_pos_of_pos vp _)
  have mem:=(actual_deep_wing_fine_grid_range (o:=o) sp LR).1
  have t0:=Tp.le.trans hT.1
  have disp (i : ℤ) (hi : i∈I) : |Y i T-(o+(i:ℝ)*step)|≤V*T := by
    obtain ⟨eq,lip⟩:=grid i ((mem i).mp hi)
    have row:=lip T ⟨t0,hT.2⟩ 0 ⟨le_rfl,by linarith only [Tp]⟩
    rwa [eq,sub_zero,abs_of_nonneg t0] at row
  have powers : (1/2:ℝ)/6000=1/12000:=by norm_num
  have stepEq : step=T₀*V^(1-1/12000:ℝ):=by dsimp only [step];rw [powers]
  have pay:=separated_scale_receiver_local_labels (c:=c) (o:=o) V1 Tp t0 hT.2 hs radb LR Y
  dsimp only at pay
  rw [←stepEq] at pay
  exact pay disp

end KS.Stability
