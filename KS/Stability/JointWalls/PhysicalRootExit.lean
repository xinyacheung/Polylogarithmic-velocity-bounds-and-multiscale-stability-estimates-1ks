import KS.Stability.JointWalls.PhysicalChildSlices
import KS.Stability.Estimates.OneOffPolylogRadius
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
theorem joint_wall_exp_zero (x : CellL2) : ancestorExp 0 x=x := by
  apply Lp.ext
  filter_upwards [cell_mulC_ae (ancestorExpC 0) x] with y H
  change _=Real.exp 0*x y at H
  change (cellMulC (ancestorExpC 0) x) y=x y
  simpa only [Real.exp_zero,one_mul] using H

theorem joint_wall_zero_conjugation (S : WallOp) : jointWallConjugatedFlow 0 0 S=S := by
  apply ContinuousLinearMap.ext
  intro x
  change ancestorExp (-(0 : C(ℝ,ℝ))) (S (ancestorExp 0 x))=S x
  rw [neg_zero,joint_wall_exp_zero,joint_wall_exp_zero]

/-- At the root the old observation is identically zero. The first
retained root layer is paid just once across all complete root windows. -/
theorem joint_wall_physical_root_exit {n z : ℕ} {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (S : Fin n → WallOp) (t : Fin (n+1) → ℝ)
    (cut : Fin (z+1) → Fin (n+1)) (start : cut 0=0) (cord : Monotone cut) (ord : Monotone t)
    (L D : ℝ → ℝ) (M α d r rough h : ℝ) (vpos : 0<M) (hθ : j.θ=M^(-(2/3+α)))
    (age : j.age≤M^d) (cap : (j.L:ℝ)≤M) (hr : 0≤r) (hq : 0≤rough) :
    let a := t 0
    let b := t (Fin.last n)
    let W := fun i => ancestorPhysical (jointWallPhysicalAncestor (fun _ : Fin 1 => j) (t i)) (L (t i)) (D (t i))
    let e := cut (Fin.last z)
    b-t e≤h →
    (∀ i : Fin z,let p := cut i.castSucc;let q := cut i.succ
      ‖jointWallConjugatedFlow (W p) (W q) (jointWallSlice S p q)‖≤Real.exp (r*(t q-t p))) →
    ‖jointWallConjugatedFlow (W e) (W (Fin.last n)) (jointWallSlice S e (Fin.last n))‖≤Real.exp (rough*(b-t e)) →
    ‖wallForwardNodes S (Fin.last n)‖≤Real.exp (r*(b-a)+M^(d+4/3-α)/4+rough*h) := by
  intro a b W e rem full tail
  have zero (s : ℝ) : ancestorPhysical 0 (L s) (D s)=0 := rfl
  have F := joint_wall_actual_child_price j S t cut start cord ord (fun _ => 0) L D M α d r rough h vpos hθ age cap hr hq rem
    (by simpa only [zero,zero_add] using full) (by simpa only [zero,zero_add] using tail)
  simpa only [zero,joint_wall_zero_conjugation] using F

/-- Only one finite-time entrance, one layer exit, and one incomplete root
window enter the price. All their powers are absorbed uniformly for the
fixed physical radius by its polylogarithmic root-amplitude bound. -/
theorem joint_wall_uniform_root_price (A σ d α κ ct r rough entrance p : ℝ)
    (hA : 0≤A) (_hd : 0≤d) (hα : 0≤α) (hκ : 0≤κ) (hct : 0≤ct) (hr : 0≤r)
    (hq : 0≤rough) (he : 0≤entrance) (hp : 0≤p) :
    ∃ B Γ : ℝ,0≤B ∧ 0≤Γ ∧ ∀ (T M τ : ℝ) (S E : WallOp),
    0≤T → 1≤M → τ≤T → M≤A*(1+Real.log (2+T))^σ →
    ‖S‖≤Real.exp (r*τ+M^(d+4/3-α)/4+rough*M^(4/3:ℝ)*(ct*M^(d-κ))) →
    ‖E‖≤Real.exp (entrance*(1+M^p)) →
    ‖S.comp E‖≤Real.exp (B+Γ*T) := by
  let q := max p (d+4/3)
  obtain ⟨J,hJ,pay⟩ := one_off_polylog_amplitude A σ q hA (hp.trans (le_max_left ..))
  let C := (1/4+rough*ct+entrance)*J
  have cpos : 0≤C := mul_nonneg (by positivity) hJ
  refine ⟨entrance+C,r+C,add_nonneg he cpos,add_nonneg hr cpos,?_⟩
  intro T M τ S E tpos Mone time amp core early
  have mp := zero_lt_one.trans_le Mone
  have Mq := pay T M tpos mp.le amp
  have stor := Real.rpow_le_rpow_of_exponent_le Mone (show d+4/3-α≤q by exact (sub_le_self _ hα).trans (le_max_right ..))
  have frag := Real.rpow_le_rpow_of_exponent_le Mone (show 4/3+(d-κ)≤q by dsimp only [q];linarith only [le_max_right p (d+4/3),hκ])
  rw [Real.rpow_add mp] at frag
  have init := Real.rpow_le_rpow_of_exponent_le Mone (le_max_left p (d+4/3))
  change M^p≤M^q at init
  have f := mul_le_mul_of_nonneg_left (frag.trans Mq) (mul_nonneg hq hct)
  have st := stor.trans Mq
  have start := mul_le_mul_of_nonneg_left (init.trans Mq) he
  apply ((S.opNorm_comp_le E).trans (mul_le_mul core early (norm_nonneg _) (Real.exp_pos _).le)).trans
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  dsimp only [C]
  nlinarith only [mul_le_mul_of_nonneg_left time hr,st,f,start]
end KS.Stability
