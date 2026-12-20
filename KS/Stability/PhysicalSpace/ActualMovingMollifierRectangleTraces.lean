import KS.Stability.PhysicalSpace.ActualMovingMollifierRectangleIntegrable

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

/-- Both true time endpoint energies are recovered from the actual
moving finite material density, whose integrability follows from the
physical trajectory and the finite receiving buffer. -/
theorem IsPhysicalLinearizedHeight.actual_moving_mollifier_rectangle_energy_traces
    {n : ℕ} (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ) (s T : ℝ≥0) (hs : 0 < s)
    (P₀ : H1) (P : C(TimeInterval T,H1)) (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P)
    (ε : ℝ) (hε : 0 < ε)
    (χ : ℝ → ℝ) (hχ : Continuous χ) (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (cur : PhysicalFiniteHeightLayer φ hφ)
    (c d : ℝ) (hcd : c ≤ d) (ha : (s : ℝ) < cur.a) (hb : cur.b < (s : ℝ)+T)
    (hL : 0 < cur.L)
    (hBuf : ∀ x ∈ Icc c d,
      x ∈ Ioo (cur.u+4*cur.age*(cur.L : ℝ)) (cur.v-4*cur.age*(cur.L : ℝ)) ∧
      ∀ y, |y-x| ≤ 4*cur.age*(cur.L : ℝ) →
        y ∈ Icc (cur.u+4*cur.age*(cur.L : ℝ)) (cur.v-4*cur.age*(cur.L : ℝ)))
    (hDeep : ∀ t ∈ Ioo cur.a cur.b, ∀ x ∈ Icc c d,
      twoFootEnvelopeIn (physicalKSGalileanHeight φ hφ cur.speed cur.epoch t) cur.age cur.u cur.v x <
        physicalKSGalileanHeight φ hφ cur.speed cur.epoch t x) :
    let ρ := physicalLinearizedHeightMollifier ε hε
    let F := actualMovingFiniteRectangleDensity φ hφ s T P₀ P ρ χ j cur
    let B := fun t x => (∑ i,(j i).observe cur.speed cur.epoch x t)+
      cur.θ*cur.bareObservation cur.speed cur.epoch t x/2
    let V := linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel ρ)
    let Y := fun t x => Real.exp (-B t x)*(χ x*V t (x+cur.speed*(t-cur.epoch)))
    (∫ t in cur.a..cur.b, ∫ x in c..d,F (t,x)) =
      ∫ x in c..d,(Y cur.b x)^2/2-(Y cur.a x)^2/2 := by
  let ρ := physicalLinearizedHeightMollifier ε hε
  obtain ⟨hcρ,hρ,_,_,_⟩ := physicalLinearizedHeightMollifier_spec ε hε
  exact hP.actual_moving_finite_rectangle_time_balance φ hφ s T hs P₀ P ρ hcρ hρ χ
    j cur c d hcd ha hb hL hBuf hDeep
    (hP.actual_moving_mollifier_rectangle_integrable φ hφ s T hs P₀ P ε hε χ hχ j cur c d hcd ha hb.le
      (fun x hx => ⟨(hBuf x hx).1.1.le,(hBuf x hx).1.2.le⟩))


end KS.Stability
