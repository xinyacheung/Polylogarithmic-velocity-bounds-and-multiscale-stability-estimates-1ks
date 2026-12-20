import KS.Stability.FiniteIntervals.HLTrueRectangleMass
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability
/-- Spatial flux for the localized square energy of the nonlinear KS
velocity. K and V are the consecutive spatial derivatives of the cutoff
and solution. Boundary cancellation uses only K₀ through K₃. -/
noncomputable def finiteHLLocalEnergyFlux (K V : ℕ → ℝ → ℝ) (ν η y : ℝ) : ℝ :=
  ν*(-(K 0 y*V 0 y*V 3 y)+K 0 y*V 1 y*V 2 y+K 1 y*V 0 y*V 2 y-
      K 1 y*(V 1 y)^2-K 2 y*V 0 y*V 1 y+K 3 y*(V 0 y)^2/2)+
  η*(-(K 0 y*V 0 y*V 1 y)+K 1 y*(V 0 y)^2/2)-K 0 y*(V 0 y)^3/3

theorem finite_HL_local_energy_flux (K V : ℕ → ℝ → ℝ) (ν η y : ℝ)
    (kd : ∀ i<4, HasDerivAt (K i) (K (i+1) y) y)
    (vd : ∀ i<4, HasDerivAt (V i) (V (i+1) y) y) :
    let T := -(ν*V 4 y)-η*V 2 y-V 0 y*V 1 y
    let B := -ν*K 0 y*(V 2 y)^2+2*ν*K 2 y*(V 1 y)^2-ν*K 4 y*(V 0 y)^2/2+
      η*K 0 y*(V 1 y)^2-η*K 2 y*(V 0 y)^2/2+K 1 y*(V 0 y)^3/3
    HasDerivAt (finiteHLLocalEnergyFlux K V ν η) (K 0 y*V 0 y*T-B) y := by
  intro T B
  have K0 := kd 0 (by decide)
  have K1 := kd 1 (by decide)
  have K2 := kd 2 (by decide)
  have K3 := kd 3 (by decide)
  have V0 := vd 0 (by decide)
  have V1 := vd 1 (by decide)
  have V2 := vd 2 (by decide)
  have V3 := vd 3 (by decide)
  have v0 := ((K0.mul V0).mul V3).neg
  have v1 := (K0.mul V1).mul V2
  have v2 := (K1.mul V0).mul V2
  have v3 := K1.mul (V1.pow 2)
  have v4 := (K2.mul V0).mul V1
  have v5 := (K3.mul (V0.pow 2)).div_const 2
  have fourth := (((((v0.add v1).add v2).sub v3).sub v4).add v5).const_mul ν
  have second := ((((K0.mul V0).mul V1).neg).add ((K1.mul (V0.pow 2)).div_const 2)).const_mul η
  have flux := (fourth.add second).sub ((K0.mul (V0.pow 3)).div_const 3)
  convert flux using 1 <;> try rfl
  dsimp [T,B]
  ring

theorem finite_HL_energy_flux_at_edge (K V : ℕ → ℝ → ℝ) (ν η y : ℝ)
    (zero : ∀ i<4,K i y=0) : finiteHLLocalEnergyFlux K V ν η y=0 := by
  simp [finiteHLLocalEnergyFlux,zero 0 (by decide),zero 1 (by decide),zero 2 (by decide),zero 3 (by decide)]
end KS.Stability
