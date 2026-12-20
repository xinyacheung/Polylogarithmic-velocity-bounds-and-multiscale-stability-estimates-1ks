import KS.Stability.FiniteIntervals.HLEnergyCutoff
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
/-- Moving the entire second-order product into the bulk removes the
positive derivative cost and leaves only a fourth-order spatial flux. -/
noncomputable def finiteHLCoerciveFlux (K V : ℕ → ℝ → ℝ) (ν y : ℝ) : ℝ :=
  ν*(-(K 0 y*V 0 y*V 3 y)+K 0 y*V 1 y*V 2 y+K 1 y*V 0 y*V 2 y-
      K 1 y*(V 1 y)^2+K 2 y*V 0 y*V 1 y-K 3 y*(V 0 y)^2/2)-K 0 y*(V 0 y)^3/3

theorem finite_HL_coercive_flux (K V : ℕ → ℝ → ℝ) (ν η y : ℝ)
    (kd : ∀ i<4, HasDerivAt (K i) (K (i+1) y) y)
    (vd : ∀ i<4, HasDerivAt (V i) (V (i+1) y) y) :
    let T := -(ν*V 4 y)-η*V 2 y-V 0 y*V 1 y
    let B := -ν*K 0 y*(V 2 y)^2-(2*ν*K 2 y+η*K 0 y)*V 0 y*V 2 y+
      ν*K 4 y*(V 0 y)^2/2+K 1 y*(V 0 y)^3/3
    HasDerivAt (finiteHLCoerciveFlux K V ν) (K 0 y*V 0 y*T-B) y := by
  intro T B
  have K0 := kd 0 (by decide)
  have K1 := kd 1 (by decide)
  have K2 := kd 2 (by decide)
  have K3 := kd 3 (by decide)
  have V0 := vd 0 (by decide)
  have V1 := vd 1 (by decide)
  have V2 := vd 2 (by decide)
  have V3 := vd 3 (by decide)
  have A := ((K0.mul V0).mul V3).neg
  have B1 := (K0.mul V1).mul V2
  have B2 := (K1.mul V0).mul V2
  have B3 := K1.mul (V1.pow 2)
  have B4 := (K2.mul V0).mul V1
  have B5 := (K3.mul (V0.pow 2)).div_const 2
  have F := ((((((A.add B1).add B2).sub B3).add B4).sub B5).const_mul ν).sub ((K0.mul (V0.pow 3)).div_const 3)
  convert F using 1 <;> try rfl
  dsimp [T,B]; ring

theorem finite_HL_coercive_flux_edge (K V : ℕ → ℝ → ℝ) (ν y : ℝ)
    (zero : ∀ i<4,K i y=0) : finiteHLCoerciveFlux K V ν y=0 := by
  simp [finiteHLCoerciveFlux,zero 0 (by decide),zero 1 (by decide),zero 2 (by decide),zero 3 (by decide)]
end KS.Stability