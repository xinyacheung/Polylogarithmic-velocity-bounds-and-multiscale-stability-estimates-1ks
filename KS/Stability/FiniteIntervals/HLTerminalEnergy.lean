import KS.Stability.FiniteIntervals.HLTerminalRectangle
import KS.Stability.FiniteIntervals.HLEnergySourceCost
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
set_option maxHeartbeats 900000
/-- Fixed old-unit cutoff on the true cylinder turns averaged mass into
terminal mass. The input four-jet is only used to justify the true identity;
the price of the positive terms uses just its zeroth and first caps. -/
theorem finite_HL_terminal_energy (J : ℕ → ℝ → ℝ → ℝ) (ν η B C : ℝ)
    (ck : ∀ i≤4,∀ y∈Icc (-1:ℝ) 1, |finiteHLEnergyCutoff i y|≤C)
    (nv : ν∈Icc (0:ℝ) 1) (nh : η∈Icc (0:ℝ) 1)
    (cj : ∀ i≤4,ContinuousOn (Function.uncurry (J i)) (Icc (0:ℝ) 2 ×ˢ Icc (-1:ℝ) 1))
    (dx : ∀ i<4,∀ t∈Icc (0:ℝ) 2,∀ y∈Icc (-1:ℝ) 1,HasDerivAt (J i t) (J (i+1) t y) y)
    (dt : ∀ t∈Icc (0:ℝ) 2,∀ y∈Icc (-1:ℝ) 1,HasDerivAt (fun z => J 0 z y)
      (-(ν*J 4 t y)-η*J 2 t y-J 0 t y*J 1 t y) t)
    (cap : ∀ t∈Icc (0:ℝ) 2,∀ y∈Icc (-1:ℝ) 1, |J 0 t y|≤2 ∧ |J 1 t y|≤B) :

      (∫ y in (-(1/2):ℝ)..1/2,(J 0 2 y)^2)≤
        32*C*(2*(∫ t in (0:ℝ)..2,∫ y in (-1:ℝ)..1,(J 0 t y)^2)+4*(2*ν+η)*B^2) := by
  let K := finiteHLEnergyCutoff


  let box := Icc (0:ℝ) 2 ×ˢ Icc (-1:ℝ) 1
  let u := J 0
  let T := fun t y => -(ν*J 4 t y)-η*J 2 t y-J 0 t y*J 1 t y
  let A := fun t y => -ν*K 0 y*(J 2 t y)^2+2*ν*K 2 y*(J 1 t y)^2-ν*K 4 y*(u t y)^2/2+
    η*K 0 y*(J 1 t y)^2-η*K 2 y*(u t y)^2/2+K 1 y*(u t y)^3/3
  let F := fun t y => (t/2)*K 0 y*(u t y)^2/2
  let G := fun t y => (t/2)*finiteHLLocalEnergyFlux K (fun i => J i t) ν η y
  let f := fun t y => K 0 y*(u t y)^2/4+(t/2)*K 0 y*u t y*T t y
  let g := fun t y => (t/2)*(K 0 y*u t y*T t y-A t y)
  let w := fun t y => (u t y)^2
  have Cj (i : ℕ) (hi : i≤4) : ContinuousOn (fun z : ℝ × ℝ => J i z.1 z.2) box :=
    (cj i hi).congr (fun z _ => by cases z; rfl)
  have C0 := Cj 0 (by decide)
  have C1 := Cj 1 (by decide)
  have C2 := Cj 2 (by decide)
  have C4 := Cj 4 (by decide)
  have cut (i : ℕ) : ContinuousOn (fun z : ℝ × ℝ => K i z.2) box :=
    ((finite_HL_energy_cutoff_cont i).comp continuous_snd).continuousOn
  have K0 := cut 0
  have K1 := cut 1
  have K2 := cut 2
  have K4 := cut 4
  have ct : ContinuousOn (fun z : ℝ × ℝ => T z.1 z.2) box := by dsimp [T]; fun_prop
  have ca : ContinuousOn (fun z : ℝ × ℝ => A z.1 z.2) box := by
    have X := ((continuousOn_const (c:= -ν)).mul K0).mul (C2.pow 2)
    have Y := ((continuousOn_const (c:=2*ν)).mul K2).mul (C1.pow 2)
    have Z := (((continuousOn_const (c:=ν)).mul K4).mul (C0.pow 2)).div_const 2
    have P := ((continuousOn_const (c:=η)).mul K0).mul (C1.pow 2)
    have Q := (((continuousOn_const (c:=η)).mul K2).mul (C0.pow 2)).div_const 2
    exact (((((X.add Y).sub Z).add P).sub Q).add ((K1.mul (C0.pow 3)).div_const 3))
  have tim : ContinuousOn (fun z : ℝ × ℝ => z.1/2) box := continuous_fst.continuousOn.div_const 2
  have cf : ContinuousOn (Function.uncurry f) box := by
    change ContinuousOn (fun z : ℝ × ℝ => K 0 z.2*(J 0 z.1 z.2)^2/4+(z.1/2)*K 0 z.2*J 0 z.1 z.2*T z.1 z.2) box
    exact ((K0.mul (C0.pow 2)).div_const 4).add (((tim.mul K0).mul C0).mul ct)
  have cg : ContinuousOn (Function.uncurry g) box := by
    change ContinuousOn (fun z : ℝ × ℝ => (z.1/2)*(K 0 z.2*J 0 z.1 z.2*T z.1 z.2-A z.1 z.2)) box
    exact tim.mul (((K0.mul C0).mul ct).sub ca)
  have cw : ContinuousOn (Function.uncurry w) box := C0.pow 2
  have ft (t : ℝ) (ht : t∈Icc (0:ℝ) 2) (y : ℝ) (hy : y∈Icc (-1:ℝ) 1) :
      HasDerivAt (fun z => F z y) (f t y) t := by
    have d := ((((hasDerivAt_id t).div_const 2).mul_const (K 0 y)).mul ((dt t ht y hy).pow 2)).div_const 2
    convert d using 1 <;> try rfl
    dsimp [f,T,u]; ring
  have gx (t : ℝ) (ht : t∈Icc (0:ℝ) 2) (y : ℝ) (hy : y∈Icc (-1:ℝ) 1) :
      HasDerivAt (G t) (g t y) y :=
    (finite_HL_local_energy_flux K (fun i => J i t) ν η y
      (fun i hi => finite_HL_energy_cutoff_deriv i hi y) (fun i hi => dx i hi t ht y hy)).const_mul (t/2)
  have zero (y : ℝ) (_ : y∈Icc (-1:ℝ) 1) : F 0 y=0 := by simp [F]
  have edge (t : ℝ) (_ : t∈Icc (0:ℝ) 2) : G t 1=G t (-1) := by
    dsimp [G]
    rw [finite_HL_energy_flux_at_edge _ _ _ _ _ (fun i hi => (finite_HL_energy_cutoff_edges i hi).2),
      finite_HL_energy_flux_at_edge _ _ _ _ _ (fun i hi => (finite_HL_energy_cutoff_edges i hi).1)]
  have price (t : ℝ) (ht : t∈Icc (0:ℝ) 2) (y : ℝ) (hy : y∈Icc (-1:ℝ) 1) :
      f t y≤g t y+2*C*w t y+C*(2*ν+η)*B^2 := by
    have P := finite_HL_energy_source_cost (finite_HL_energy_cutoff_nonneg y)
      ((le_abs_self _).trans (ck 0 (by decide) y hy)) (ck 1 (by decide) y hy) (ck 2 (by decide) y hy)
      (ck 4 (by decide) y hy) (cap t ht y hy).1 (cap t ht y hy).2 (u₂:=J 2 t y) nv nh
      (show t/2∈Icc (0:ℝ) 1 from ⟨by linarith only [ht.1],by linarith only [ht.2]⟩)
    change K 0 y*(u t y)^2/4+(t/2)*A t y≤2*C*(u t y)^2+C*(2*ν+η)*B^2 at P
    dsimp only [f,g,w]; linarith only [P]
  have rect := finite_HL_terminal_rectangle cf cg cw ft gx zero edge price
  have two : (2:ℝ)∈Icc 0 2 := ⟨by norm_num,le_rfl⟩
  have Cu : ContinuousOn (u 2) (Icc (-1:ℝ) 1) := C0.comp (continuous_const.prodMk continuous_id).continuousOn (fun z hz => ⟨two,hz⟩)
  have Ch : ContinuousOn (F 2) (Icc (-1:ℝ) 1) :=
    (((continuousOn_const (c:=(2:ℝ)/2)).mul (finite_HL_energy_cutoff_cont 0).continuousOn).mul (Cu.pow 2)).div_const 2
  have le (y : ℝ) (hy : y∈Icc (-(1/2):ℝ) (1/2)) : (u 2 y)^2≤32*F 2 y := by
    have h := mul_le_mul_of_nonneg_right (finite_HL_energy_cutoff_core hy) (sq_nonneg (u 2 y))
    dsimp [F,K]; linarith only [h]
  have thin : Icc (-(1/2):ℝ) (1/2)⊆Icc (-1:ℝ) 1 := Icc_subset_Icc (by norm_num) (by norm_num)
  have cmp := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (-(1/2):ℝ)≤1/2)
    (((Cu.pow 2).mono thin).intervalIntegrable_of_Icc (by norm_num))
    (((Ch.mono thin).intervalIntegrable_of_Icc (by norm_num)).const_mul 32) le
  have nonnegF (y : ℝ) : 0≤F 2 y := by
    have kpos := finite_HL_energy_cutoff_nonneg y
    dsimp only [F,K]; positivity
  have widen := intervalIntegral.integral_mono_interval (μ:=volume) (f:=F 2) (by norm_num : (-1:ℝ)≤ -(1/2))
    (by norm_num : (-(1/2):ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1)
    (Filter.Eventually.of_forall nonnegF) (Ch.intervalIntegrable_of_Icc (by norm_num : (-1:ℝ)≤1))
  rw [intervalIntegral.integral_const_mul] at cmp
  change _≤32*C*(2*(∫ t in (0:ℝ)..2,∫ y in (-1:ℝ)..1,w t y)+4*(2*ν+η)*B^2)
  change (∫ y in (-(1/2):ℝ)..1/2,(J 0 2 y)^2)≤32*∫ x in (-(1/2):ℝ)..1/2,F 2 x at cmp
  exact cmp.trans ((mul_le_mul_of_nonneg_left (widen.trans rect) (by norm_num : (0:ℝ)≤32)).trans_eq (by ring))
end KS.Stability
