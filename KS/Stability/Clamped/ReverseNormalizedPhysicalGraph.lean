import KS.Stability.PhysicalSpace.ActualReverseReservedGraph
import KS.Stability.Estimates.ChronologicalReverseJet

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}

theorem physical_reverse_age_slice
    {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ}
    {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
    (W : ReverseClampedEvolution φ hφ s l d v e M f)
    (r : ℝ) (hr : r ∈ Icc 0 T.val) :
    W.physicalPath (projIcc 0 T.val T.property r)=
      W.agePath (projIcc 0 T.val T.property (T.val-r)) := by
  have ht : T.val-r ∈ Icc (0:ℝ) T.val := ⟨sub_nonneg.mpr hr.2,sub_le_self _ hr.1⟩
  rw [projIcc_of_mem T.property hr,projIcc_of_mem T.property ht]
  rfl

variable {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
  {s left d v M : ℝ} {f : CellL2}
  (W : ReverseClampedEvolution φ hφ s (affineWall T left v)
    (ContinuousMap.const (TimeInterval T) d) v 0 M f)

noncomputable def reversePhysicalWeightedCurvature (β : ℝ) :
    Lp CellL2 2 (volume : Measure ℝ) :=
  timeReflection T.val (reverseWeightCurvature W (cellExpC β)
    (β • cellExpC β) (β^2 • cellExpC β))

/-- The SAME actual reverse solution, now in increasing physical time. The
full remaining physical interval corresponds to the original age prefix. -/
theorem reverse_physical_reserved_graph (hs : 0<s) (hd : 0<d)
    (β k : ℝ) (hk : 1≤k) (hβ : |β|≤d*k)
    (hU : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      |physicalKSHeightSlope φ hφ (s+t.val)
        (affineWall T left v t+d*y.val)-v|≤k^3)
    (a : ℝ) (ha : a ∈ Icc 0 T.val) :
    let θ := projIcc 0 T.val T.property
    let E := fun r => ‖cellExp β (W.physicalPath (θ r))‖^2
    let Z := reversePhysicalWeightedCurvature W β
    E a+(∫ r in a..T.val,d⁻¹^4*‖Z r‖^2+k^4*E r) ≤
      ‖cellExp β f‖^2*Real.exp ((128*k^4+k^4)*(T.val-a)) := by
  intro θ E Z
  let Ea := fun r => ‖cellExp β (W.agePath (θ r))‖^2
  let Za := reverseWeightCurvature W (cellExpC β)
    (β • cellExpC β) (β^2 • cellExpC β)
  have he (r : ℝ) (hr : r ∈ Icc 0 T.val) : E r=Ea (T.val-r) := by
    change ‖cellExp β (W.physicalPath (θ r))‖^2=_
    rw [physical_reverse_age_slice W r hr]
  have hInt : (∫ r in a..T.val,d⁻¹^4*‖Z r‖^2+k^4*E r)=
      ∫ r in 0..(T.val-a),d⁻¹^4*‖Za r‖^2+k^4*Ea r := by
    calc
      _ = ∫ r in a..T.val,d⁻¹^4*‖Za (T.val-r)‖^2+k^4*Ea (T.val-r) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [time_reflection_ae T.val Za] with r hr
        intro hi
        rw [uIoc_of_le ha.2] at hi
        have hs' : r ∈ Icc 0 T.val := ⟨ha.1.trans hi.1.le,hi.2⟩
        change Z r=Za (T.val-r) at hr
        rw [hr,he r hs']
      _ = _ := by
        simpa only [sub_self] using intervalIntegral.integral_comp_sub_left
          (f := fun r => d⁻¹^4*‖Za r‖^2+k^4*Ea r) (a := a) (b := T.val) T.val
  rw [he a ha,hInt]
  exact actual_reverse_reserved_graph W hs hd β k hk hβ hU (T.val-a)
    ⟨sub_nonneg.mpr ha.2,sub_le_self _ ha.1⟩

/-- Normalizing the affine exponential multiplies value, true curvature and
terminal data by EXACTLY the same scalar. There is no hidden offset cost. -/
theorem reverse_normalized_physical_graph (hs : 0<s) (hd : 0<d)
    (β offset k : ℝ) (hk : 1≤k) (hβ : |β|≤d*k)
    (hU : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      |physicalKSHeightSlope φ hφ (s+t.val)
        (affineWall T left v t+d*y.val)-v|≤k^3)
    (a : ℝ) (ha : a ∈ Icc 0 T.val) :
    let θ := projIcc 0 T.val T.property
    let E := fun r => ‖Real.exp (-offset) • cellExp β (W.physicalPath (θ r))‖^2
    let Z := fun r => Real.exp (-offset) • reversePhysicalWeightedCurvature W β r
    E a+(∫ r in a..T.val,d⁻¹^4*‖Z r‖^2+k^4*E r) ≤
      ‖Real.exp (-offset) • cellExp β f‖^2*Real.exp ((128*k^4+k^4)*(T.val-a)) := by
  intro θ E Z
  let c := Real.exp (-offset)^2
  let E₀ := fun r => ‖cellExp β (W.physicalPath (θ r))‖^2
  let Z₀ := reversePhysicalWeightedCurvature W β
  have he (r : ℝ) : E r=c*E₀ r := by
    dsimp only [E,E₀,c]
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow]
  have hz (r : ℝ) : ‖Z r‖^2=c*‖Z₀ r‖^2 := by
    dsimp only [Z,Z₀,c]
    rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow]
  have hInt : (∫ r in a..T.val,d⁻¹^4*‖Z r‖^2+k^4*E r)=
      c*(∫ r in a..T.val,d⁻¹^4*‖Z₀ r‖^2+k^4*E₀ r) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    change d⁻¹^4*‖Z r‖^2+k^4*E r=c*(d⁻¹^4*‖Z₀ r‖^2+k^4*E₀ r)
    rw [hz,he]
    ring
  have H := mul_le_mul_of_nonneg_left
    (reverse_physical_reserved_graph W hs hd β k hk hβ hU a ha) (sq_nonneg (Real.exp (-offset)))
  rw [he a,hInt]
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,mul_pow]
  dsimp only [c,E₀,Z₀,θ] at *
  nlinarith only [H]

end KS.Stability

