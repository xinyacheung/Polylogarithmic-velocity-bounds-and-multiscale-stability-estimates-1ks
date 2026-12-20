import KS.Stability.JointWalls.OpenInitial
open Set Filter MeasureTheory intervalIntegral
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Derive the closed graph estimate solely from compact *interior* shell
balances and the actual strong datum/weak outer trace. -/
theorem joint_wall_interior_balance (E D : ℝ → ℝ) (s T L : ℝ) (ht : 0≤T) (hL : 0≤L)
    (trace : ∃ U : ℝ → CellL2,(∀ z,Continuous (fun r => inner ℝ (U r) z)) ∧ ∀ r,‖U r‖^2=E r)
    (iE : IntervalIntegrable E volume 0 T) (iD : IntervalIntegrable D volume 0 T)
    (hD : ∀ r,0≤D r) (cont : ContinuousAt E 0)
    (slices : ∀ a h,0<a → a<h → h<T → ∃ F : ℝ → ℝ,IntervalIntegrable F volume (s+T-h) (s+T-a) ∧
      E h-E a=(∫ t in (s+T-h)..(s+T-a),F t) ∧
      ∀ᵐ r ∂volume.restrict (Ioc a h),F (s+T-r)+D r≤L*E r) :
    ∀ b∈Icc 0 T,E b+(∫ r in 0..b,D r)≤E 0*Real.exp (L*b) := by
  obtain ⟨U,weak,eq⟩ := trace
  have Eeq : (fun r => ‖U r‖^2)=E := funext eq
  have H := joint_wall_open_initial E D T L ht iE iD cont (by
    intro a h a0 ah hT
    obtain ⟨F,iF,ends,pay⟩ := slices a h a0 ah hT
    have rr (x : ℝ) : s+T-(s+T-x)=x := by ring
    have fi := iF.comp_sub_left (s+T)
    rw [rr,rr] at fi
    have sub : uIcc a h ⊆ uIcc 0 T := by rw [uIcc_of_le ah.le,uIcc_of_le ht];exact Icc_subset_Icc a0.le hT.le
    have id := iD.mono_set sub
    have ie := iE.mono_set sub
    have flip := intervalIntegral.integral_comp_sub_left (a:=a) (b:=h) F (s+T)
    rw [ends,←flip,←intervalIntegral.integral_add fi.symm id,←intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le ah.le,intervalIntegral.integral_of_le ah.le]
    exact integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le ah.le).1 (fi.symm.add id))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ah.le).1 (ie.const_mul L)) pay)
  have IH : ∀ h,0≤h → h<T → ‖U h‖^2-‖U 0‖^2+(∫ r in 0..h,D r)≤L*(∫ r in 0..h,‖U r‖^2) := by simpa only [eq] using H
  have win := weak_terminal_dissipation U D T L ht hL weak (Eeq.symm ▸ iE) iD hD IH
  simpa only [eq] using win
end KS.Stability