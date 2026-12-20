import KS.Stability.JointWalls.RootFiniteToLine
import KS.Stability.JointWalls.RootGridPrice
import KS.Stability.JointWalls.RootInitialTrace
import KS.Stability.Estimates.StrictPairFromPrimitive
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Reduce the physical all-time primitive estimate to the actual clamped
root products, uniformly in the cutoff radius and the terminal window.
The logarithmic intercept becomes the multiplicative constant exp(b). -/
theorem joint_wall_primitive_from_root_grid (R : ℝ≥0) (b γ : ℝ) (hb : 0≤b)
    (root : ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ),‖h1D1 φ‖≤(R:ℝ) →
      ∀ δ H : ℝ≥0,0<δ → δ≤1 → ∀ᶠ n : ℕ in atTop,
        JointWallRootGridPrice φ hφ (2+(δ:ℝ)) H ((n:ℝ)+1) (Real.exp (b+γ*((δ:ℝ)+H.val)))) :
    PrimitiveRate R (Real.exp b) γ := by
  apply joint_wall_root_initial_trace R (Real.exp b) γ ((Real.one_le_exp_iff).mpr hb)
  intro φ hφ rad A r z V P sol _ pos ord near
  let δ := timeNNReal z
  let H : ℝ≥0 := ⟨r.val-z.val,sub_nonneg.mpr ord⟩
  have clock : (δ:ℝ)+H.val=r.val := by change z.val+(r.val-z.val)=r.val;ring
  have endt : δ+H≤A := by change (δ:ℝ)+H.val≤A.val;rw [clock];exact r.property.2
  let K := Real.exp (b+γ*r.val)
  have out := sol.root_finite_to_line φ hφ 2 A (by norm_num) V P δ H pos endt K (Real.exp_pos _).le
  have Hc := out (by
    filter_upwards [root φ hφ rad δ H pos near] with n price
    dsimp only
    intro g
    have two : ((2:ℝ≥0):ℝ)=(2:ℝ) := by norm_num
    have price' : JointWallRootGridPrice φ hφ (((2:ℝ≥0):ℝ)+(δ:ℝ)) H ((n:ℝ)+1) K := by
      simpa only [two,clock,K] using price
    set_option pp.explicit true in
      exact price'.receiver (add_pos_of_pos_of_nonneg (by norm_num) δ.property) (by positivity) g)
  let t0 : TimeInterval A := ⟨δ,δ.property,(le_add_of_nonneg_right H.property).trans endt⟩
  let t1 : TimeInterval A := ⟨(δ:ℝ)+H.val,add_nonneg δ.property H.property,endt⟩
  have E : ‖h1ToL2 (P t1)‖≤K*‖h1ToL2 (P t0)‖ := Hc
  have left : t1=r := Subtype.ext clock
  have e0 : t0=z := Subtype.ext rfl
  calc
    ‖h1ToL2 (P r)‖ = ‖h1ToL2 (P t1)‖ := congrArg (fun t=>‖h1ToL2 (P t)‖) left.symm
    _ ≤ K*‖h1ToL2 (P t0)‖ := E
    _ = _ := by rw [e0];simp only [K,Real.exp_add]
/-- Uniform canonical root prices imply the all-time H² difference
estimate with both constants chosen before the horizon and both heights. -/
theorem joint_wall_strict_pair_from_root_grid (R : ℝ≥0) (b γ : ℝ) (hb : 0≤b) (hγ : 0≤γ)
    (root : ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ),‖h1D1 φ‖≤(R:ℝ) →
      ∀ δ H : ℝ≥0,0<δ → δ≤1 → ∀ᶠ n : ℕ in atTop,
        JointWallRootGridPrice φ hφ (2+(δ:ℝ)) H ((n:ℝ)+1) (Real.exp (b+γ*((δ:ℝ)+H.val)))) :
    ∃ C β : ℝ, 0<C ∧ 0≤β ∧ ∀ (T : ℝ≥0) (V W : RealH3),
      ‖h1D1 (h3ToH1 V.val)‖≤(R:ℝ) → ‖h1D1 (h3ToH1 W.val)‖≤(R:ℝ) →
      ∀ t : TimeInterval T,
      h2N2 (h3D1ToH2 (finiteH3HeightSolutionMap T V t)-h3D1ToH2 (finiteH3HeightSolutionMap T W t))≤
        C*Real.exp (β*t.val)*h2N2 (h3D1ToH2 (V.val-W.val)) :=
  strict_pair_from_primitive R ⟨Real.exp b,γ,(Real.exp_pos b).le,hγ,joint_wall_primitive_from_root_grid R b γ hb root⟩
end KS.Stability