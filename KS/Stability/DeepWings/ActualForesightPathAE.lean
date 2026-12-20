import KS.Stability.DeepWings.ActualForesightPath
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology
namespace KS.Stability

/-- A real finite foresight path and its action have actual simultaneous
time derivatives a.e. on the protected open window. No branch selection
is differentiated. -/
theorem actual_deep_wing_foresight_along_path_ae (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {s t a b h Q B : ℝ} (ab : a≤b)
    (hp : 0<h) (Qp : 0≤Q) (Bp : 0≤B)
    (sp : 0<s) (room : ∀ x∈Icc a b,|x|≤B)
    (X : ℝ → ℝ) (K J : ℝ≥0)
    (xl : LipschitzOnWith J X (Icc s t)) (xr : ∀ τ∈Icc s t,|X τ|≤Q)
    (height : ∀ x∈Icc a b,LipschitzOnWith K (fun t => physicalKSHeight φ hφ t x) (Icc s t)) :
    let F := fun τ => finiteProtectedHLValue (physicalKSHeight φ hφ τ) a b h (X τ)
    ∀ᵐ τ ∂(volume.restrict (Ioc s t)),
      HasDerivAt X (deriv X τ) τ ∧ HasDerivAt F (deriv F τ) τ := by
  intro F
  obtain ⟨C,c⟩ := actual_deep_wing_foresight_along_path_lipschitz φ hφ ab hp Qp Bp sp room X K J xl xr height
  have xO := xl.mono (show Ioo s t⊆Icc s t from Ioo_subset_Icc_self)
  have fO := c.mono (show Ioo s t⊆Icc s t from Ioo_subset_Icc_self)
  rw [←restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_of_ae xO.ae_differentiableWithinAt_of_mem_real,
    ae_restrict_of_ae fO.ae_differentiableWithinAt_of_mem_real,
    ae_restrict_mem measurableSet_Ioo] with τ xD fD hτ
  have nt := Ioo_mem_nhds hτ.1 hτ.2
  exact ⟨((xD hτ).differentiableAt nt).hasDerivAt,((fD hτ).differentiableAt nt).hasDerivAt⟩

end KS.Stability
