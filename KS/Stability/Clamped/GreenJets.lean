import KS.Stability.Clamped.GreenLinear
import KS.Stability.Clamped.GreenEnergy
open Set MeasureTheory
open scoped ContDiff
namespace KS.Stability

noncomputable def greenJetC (m : ℕ) (hm : m ≤ 4) : C(ℝ,ℝ) →ₗ[ℝ] C(ℝ,ℝ) where
  toFun f := ⟨iteratedDeriv m (cellGreen f), (clamped_green_inverse f.continuous).1.continuous_iteratedDeriv m (by exact_mod_cast hm)⟩
  map_add' f g := by
    ext x
    have H (q : C(ℝ,ℝ)) : ContDiffAt ℝ m (cellGreen q) x := ((clamped_green_inverse q.continuous).1.of_le (by exact_mod_cast hm)).contDiffAt
    have eqn : cellGreen (f+g) = cellGreen f+cellGreen g :=
      congrArg (fun q : C(ℝ,ℝ) => (q : ℝ → ℝ)) (greenC.map_add f g)
    exact (congrArg (fun q => iteratedDeriv m q x) eqn).trans (iteratedDeriv_add (H f) (H g))
  map_smul' c f := by
    ext x
    have eqn : cellGreen (c • f) = fun y => c*(cellGreen f y) :=
      congrArg (fun q : C(ℝ,ℝ) => (q : ℝ → ℝ)) (greenC.map_smul c f)
    exact (congrArg (fun q => iteratedDeriv m q x) eqn).trans (iteratedDeriv_const_mul_field c _)

noncomputable def greenJetRaw (m : ℕ) (hm : m ≤ 4) : C(ℝ,ℝ) →ₗ[ℝ] CellL2 :=
  cellRestrict.comp (greenJetC m hm)

theorem green_jet_rep (m : ℕ) (hm : m ≤ 4) (f : C(ℝ,ℝ)) :
    greenJetRaw m hm f =ᵐ[cellMeasure] iteratedDeriv m (cellGreen f) :=
  cell_restrict_ae _

theorem green_energy_identity (f g : C(ℝ,ℝ)) :
    inner ℝ (greenJetRaw 2 (by decide) f) (greenJetRaw 2 (by decide) g) =
      inner ℝ (greenJetRaw 0 (by decide) f) (cellRestrict g) := by
  rw [cell_inner_from_reps (green_jet_rep 2 _ f).symm (green_jet_rep 2 _ g).symm,
    cell_inner_from_reps (green_jet_rep 0 _ f).symm (cell_restrict_ae g).symm,
    iteratedDeriv_zero]
  exact green_pair f g f.continuous g.continuous

theorem green_jet_chain (f : C(ℝ,ℝ)) :
    ‖greenJetRaw 0 (by decide) f‖ ≤ ‖greenJetRaw 1 (by decide) f‖ ∧
    ‖greenJetRaw 1 (by decide) f‖ ≤ ‖greenJetRaw 2 (by decide) f‖ ∧
    ‖greenJetRaw 2 (by decide) f‖ ≤ ‖cellRestrict f‖ := by
  let J := fun m (h : m ≤ 4) => greenJetRaw m h f
  have H (m : ℕ) (hm : m ≤ 4) : ‖J m hm‖^2 = ∫ y in (0:ℝ)..1,(iteratedDeriv m (cellGreen f) y)^2 := by
    rw [← real_inner_self_eq_norm_sq,cell_inner_from_reps (green_jet_rep m hm f).symm (green_jet_rep m hm f).symm]
    simp only [sq]
  obtain ⟨hF,f0,_,df0,_,_⟩ := clamped_green_inverse f.continuous
  obtain ⟨a,b⟩ := clamped_lower_jets _ (hF.of_le (by decide)) f0 df0
  have h0 := H 0 (by decide); have h1 := H 1 (by decide); have h2 := H 2 (by decide)
  simp only [iteratedDeriv_zero,iteratedDeriv_one] at h0 h1
  have j0 : ‖J 0 (by decide)‖ ≤ ‖J 1 (by decide)‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h0.le.trans (a.trans h1.symm.le))
  have j1 : ‖J 1 (by decide)‖ ≤ ‖J 2 (by decide)‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1.le.trans (b.trans h2.symm.le))
  refine ⟨j0,j1,?_⟩
  have he := green_energy_identity f f
  rw [real_inner_self_eq_norm_sq] at he
  have hc : ‖J 2 (by decide)‖^2 ≤ ‖J 2 (by decide)‖*‖cellRestrict f‖ :=
    he.le.trans ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (j0.trans j1) (norm_nonneg _)))
  by_cases hz : 0 < ‖J 2 (by decide)‖
  · exact (mul_le_mul_iff_right₀ hz).mp (by simpa only [sq] using hc)
  · exact (le_of_not_gt hz).trans (norm_nonneg _)

end KS.Stability