import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Int.Interval
open Set
namespace KS.Stability

/-- Count actual labels captured from an open interval of the original
grid, allowing a loss of two labels at the endpoints. -/
theorem actual_deep_wing_maturity_multiplicity
    {o step α β T z : ℝ} (sp : 0<step) (I : Finset ℤ) (Y : ℤ→ℝ→ℝ)
    (base : ∀ i : ℤ,o+(i:ℝ)*step∈Ioo α β → i∈I)
    (capture : ∀ i : ℤ,o+(i:ℝ)*step∈Ioo α β → Y i T=z) :
    (β-α)/step-2 ≤ ((I.filter (fun i => Y i T=z)).card:ℝ) := by
  let a := (α-o)/step
  let b := (β-o)/step
  let J := Finset.Ico (⌊a⌋+1) ⌊b⌋
  have sub : J⊆I.filter (fun i => Y i T=z) := by
    intro i hi
    have H := Finset.mem_Ico.mp hi
    have x : a<(i:ℝ) := (Int.lt_floor_add_one a).trans_le (by exact_mod_cast H.1)
    have y : (i:ℝ)<b := (show (i:ℝ)<(⌊b⌋:ℝ) by exact_mod_cast H.2).trans_le (Int.floor_le b)
    have room : o+(i:ℝ)*step∈Ioo α β := by
      exact ⟨by linarith only [(div_lt_iff₀ sp).mp x],
        by linarith only [(lt_div_iff₀ sp).mp y]⟩
    exact Finset.mem_filter.mpr ⟨base i room,capture i room⟩
  have count : (J.card:ℝ)≤((I.filter (fun i => Y i T=z)).card:ℝ) := by
    exact_mod_cast Finset.card_le_card sub
  have low : (⌊a⌋:ℝ)≤a := Int.floor_le a
  have high : b<(⌊b⌋:ℝ)+1 := Int.lt_floor_add_one b
  have lower : (⌊b⌋:ℝ)-((⌊a⌋:ℝ)+1)≤(J.card:ℝ) := by
    dsimp only [J]
    rw [Int.card_Ico]
    let d : ℤ := ⌊b⌋-(⌊a⌋+1)
    rw [← Int.cast_one (R:=ℝ),← Int.cast_add,← Int.cast_sub]
    change (d:ℝ)≤(d.toNat:ℝ)
    by_cases h : 0≤d
    · exact_mod_cast (Int.toNat_of_nonneg h).ge
    · exact (Int.cast_nonpos.mpr (le_of_not_ge h)).trans (Nat.cast_nonneg _)
  have span : (β-α)/step=b-a := by dsimp only [a,b]; rw [←sub_div]; congr 1; ring
  linarith only [span,low,high,lower,count]

/-- The actual two-ray maturity witness supplies all labels in an
interval of length at least the true old age times the half-jump. -/
theorem actual_deep_wing_fiber_card_from_two_ray_maturity
    {o step L R T z t A : ℝ} (sp : 0<step) (I : Finset ℤ) (Y : ℤ→ℝ→ℝ)
    (base : ∀ i : ℤ,o+(i:ℝ)*step∈Icc L R → i∈I)
    (mature : ∃ α∈Icc L R,∃ β∈Icc L R,t*A≤β-α ∧
      ∀ i : ℤ,o+(i:ℝ)*step∈Ioo α β → Y i T=z) :
    t*A/step-2 ≤ ((I.filter (fun i => Y i T=z)).card:ℝ) := by
  obtain ⟨α,ha,β,hb,width,each⟩ := mature
  have actual := actual_deep_wing_maturity_multiplicity sp I Y
    (fun i h => base i ⟨ha.1.trans h.1.le,h.2.le.trans hb.2⟩) each
  exact (sub_le_sub_right (div_le_div_of_nonneg_right width sp.le) 2).trans actual

/-- A true late two-ray cluster on the source scale contributes a
power of the ambient amplitude many old labels. -/
theorem actual_deep_wing_native_fiber_card
    {V u θ o step L R T z t T₀ A : ℝ} (V1 : 1≤V) (T0p : 0<T₀)
    (age : T₀/2≤t) (jump : V^(1-θ)/8≤A)
    (grid : step=T₀*V^(1-u)) (large : 64≤V^(u-θ)) (I : Finset ℤ) (Y : ℤ→ℝ→ℝ)
    (base : ∀ i : ℤ,o+(i:ℝ)*step∈Icc L R → i∈I)
    (mature : ∃ α∈Icc L R,∃ β∈Icc L R,t*A≤β-α ∧
      ∀ i : ℤ,o+(i:ℝ)*step∈Ioo α β → Y i T=z) :
    V^(u-θ)/32≤((I.filter (fun i => Y i T=z)).card:ℝ) := by
  have Vp := zero_lt_one.trans_le V1
  have jp : 0<V^(1-θ)/8 := by positivity
  have sp : 0<step := by rw [grid]; exact mul_pos T0p (Real.rpow_pos_of_pos Vp _)
  have old := actual_deep_wing_fiber_card_from_two_ray_maturity sp I Y base mature
  have compare := div_le_div_of_nonneg_right
    (mul_le_mul age jump jp.le ((by positivity : 0≤T₀/2).trans age)) sp.le
  have e : (T₀/2*(V^(1-θ)/8))/step=V^(u-θ)/16 := by
    rw [grid,show (u-θ:ℝ)=(1-θ)-(1-u) by ring,Real.rpow_sub Vp (1-θ) (1-u)]
    field_simp [T0p.ne',(Real.rpow_pos_of_pos Vp (1-u)).ne']
    norm_num
  rw [e] at compare
  linarith only [old,compare,large]

end KS.Stability
