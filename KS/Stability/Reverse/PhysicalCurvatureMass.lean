import KS.Stability.Reverse.PhysicalZeroJet
import KS.Stability.JointWalls.WallSpatialIsometry
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

/-- The dissipative physical H² slot has exactly four inverse powers of
the positive width when written as the squared reference curvature norm. -/
theorem reverse_physical_curvature_mass {p dp z : CellL2}
    (H : C1ZeroExtension p dp z) (l w : ℝ) (hw : 0<w) :
    let b := (Real.sqrt w)⁻¹
    let Y := fun x : ℝ => b*jetRep z ((x-l)/w)
    (∫ x,(deriv (deriv Y) x)^2)=w⁻¹^4*‖z‖^2 := by
  intro b Y
  obtain ⟨_,_,_,_,_,_,_,_,D2⟩ := reverse_physical_zero_jet H l w hw
  have E : (fun x => (deriv (deriv Y) x)^2) =ᵐ[volume]
      (Ioc l (l+w)).indicator (fun x => (b/w/w)^2*(z ((x-l)/w))^2) := by
    filter_upwards [D2] with x D
    change deriv (deriv Y) x=(b/w/w)*cellZeroExtend z ((x-l)/w) at D
    rw [D,mul_pow]
    have eq : (x-l)/w∈Ioc (0:ℝ) 1 ↔ x∈Ioc l (l+w) := by
      constructor
      · intro k
        exact ⟨sub_pos.mp ((div_pos_iff_of_pos_right hw).mp k.1),
          by linarith [(div_le_iff₀ hw).mp k.2]⟩
      · intro k
        exact ⟨div_pos (sub_pos.mpr k.1) hw,(div_le_iff₀ hw).mpr (by linarith [k.2])⟩
    by_cases h : x∈Ioc l (l+w)
    · simp [cellZeroExtend,h,eq.mpr h]
    · have hnot : (x-l)/w∉Ioc (0:ℝ) 1 := fun k => h (eq.mp k)
      simp only [cellZeroExtend,indicator_of_notMem hnot,indicator_of_notMem h,zero_pow (by decide : 2≠0),mul_zero]
  rw [integral_congr_ae E,integral_indicator measurableSet_Ioc,
    ←intervalIntegral.integral_of_le (le_add_of_nonneg_right hw.le),
    intervalIntegral.integral_const_mul,wall_integral_change l w hw (fun y => (z y)^2)]
  have hn : (∫ y in (0:ℝ)..1,(z y)^2)=‖z‖^2 := by
    rw [←real_inner_self_eq_norm_sq,cell_inner_from_reps (f := (z:ℝ → ℝ)) (g := (z:ℝ → ℝ)) (by rfl) (by rfl)]
    simp only [sq]
  rw [hn]
  dsimp only [b]
  rw [div_pow,div_pow,inv_pow,Real.sq_sqrt hw.le]
  field_simp
end KS.Stability
