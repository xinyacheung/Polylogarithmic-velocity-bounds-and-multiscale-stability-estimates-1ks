import KS.Stability.Estimates.WeakTerminalDissipation
import KS.Stability.Reverse.PhysicalTimeAssembly
open Set Filter MeasureTheory intervalIntegral
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Each open subinterval may use its own integrable physical energy density.
The terminal endpoint uses the actual weak trace of the same weighted path. -/
theorem joint_wall_graph_balance (E D : ℝ → ℝ) (s T L : ℝ) (ht : 0≤T) (hL : 0≤L)
    (trace : ∃ U : ℝ → CellL2,(∀ z,Continuous (fun r => inner ℝ (U r) z)) ∧ ∀ r,‖U r‖^2=E r)
    (iE : IntervalIntegrable E volume 0 T) (iD : IntervalIntegrable D volume 0 T)
    (hD : ∀ r,0≤D r)
    (slices : ∀ h,0≤h → h<T → ∃ F : ℝ → ℝ,IntervalIntegrable F volume (s+T-h) (s+T) ∧
      E h-E 0=(∫ t in (s+T-h)..(s+T),F t) ∧
      ∀ᵐ r ∂volume.restrict (Ioc 0 h),F (s+T-r)+D r≤L*E r) :
    ∀ b∈Icc 0 T,E b+(∫ r in 0..b,D r)≤E 0*Real.exp (L*b) := by
  obtain ⟨U,weak,eq⟩ := trace
  have Eeq : (fun r => ‖U r‖^2)=E := funext eq
  have H (h : ℝ) (h0 : 0≤h) (hT : h<T) : E h-E 0+(∫ r in 0..h,D r)≤L*(∫ r in 0..h,E r) := by
    obtain ⟨F,iF,ends,pay⟩ := slices h h0 hT
    have rr : s+T-(s+T-h)=h := by ring
    have r0 : s+T-(s+T)=0 := sub_self _
    have fi := iF.comp_sub_left (s+T)
    rw [rr,r0] at fi
    have sub : uIcc 0 h ⊆ uIcc 0 T := by rw [uIcc_of_le h0,uIcc_of_le ht];exact Icc_subset_Icc_right hT.le
    have id := iD.mono_set sub
    have ie := iE.mono_set sub
    have flip := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=h) F (s+T)
    rw [sub_zero] at flip
    rw [ends,←flip,←intervalIntegral.integral_add fi.symm id,←intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_of_le h0,intervalIntegral.integral_of_le h0]
    exact integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le h0).1 (fi.symm.add id))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le h0).1 (ie.const_mul L)) pay
  have IH : ∀ h,0≤h → h<T → ‖U h‖^2-‖U 0‖^2+(∫ r in 0..h,D r)≤L*(∫ r in 0..h,‖U r‖^2) := by
    simpa only [eq] using H
  have win := weak_terminal_dissipation U D T L ht hL weak (Eeq.symm ▸ iE) iD hD IH
  simpa only [eq] using win
end KS.Stability