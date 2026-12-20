import KS.Stability.PhysicalSpace.LinearizedHeightTestTime
open Set
open scoped NNReal
namespace KS.Stability
theorem joint_wall_root_clock (s δ H T r : ℝ) (hs : 0<s) (hδ : 0≤δ) (hr : 0≤r) (stop : r≤H) (cap : δ+H≤T) :
    0<s+δ+H-r ∧ s+δ≤s+δ+H-r ∧ s+δ+H-r≤s+T ∧ s+δ+H-r-s∈Icc 0 T := by
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  exact ⟨by linarith,by linarith⟩
end KS.Stability