import KS.Stability.Estimates.CellFinitePartition
import KS.Stability.Estimates.GeometricSchur

open Set Filter MeasureTheory
open scoped BigOperators NNReal InnerProduct Function
namespace KS.Stability

theorem half_near_far_clocks (N : ℝ) (hN : 0≤N) :
    let K := fun i j : ℤ => if 2≤(i-j).natAbs then (1/2:ℝ)^((i-j).natAbs-1) else N
    (∀ i (J : Finset ℤ),∑ j∈J,K i j≤3*N+6) ∧
      (∀ j (I : Finset ℤ),∑ i∈I,K i j≤3*N+6) := by
  intro K
  let F := fun i j : ℤ => if 2≤(i-j).natAbs then (1/2:ℝ)^((i-j).natAbs-1) else 0
  have HF0 := geometric_schur_clocks F 2 (1/2) (by norm_num) (by norm_num) (by norm_num) (by
    intro i j
    dsimp only [F]
    split_ifs with h
    · have he : (i-j).natAbs=((i-j).natAbs-1)+1 := by omega
      conv_rhs => rw [he,pow_succ]
      linarith
    · positivity)
  norm_num at HF0
  let A := fun i j : ℤ => if j=i then N else 0
  have hA (i : ℤ) (J : Finset ℤ) : ∑ j∈J,A i j≤N := by
    classical
    dsimp only [A]
    simp only [Finset.sum_ite_eq']
    split_ifs <;> first | exact hN | exact le_rfl
  have hr (i : ℤ) (J : Finset ℤ) : ∑ j∈J,K i j≤3*N+6 := by
    have H (j : ℤ) : K i j≤A (i-1) j+A i j+A (i+1) j+F i j := by
      by_cases hh : 2≤(i-j).natAbs
      · simp only [K,F,ite_eq_left hh]; dsimp [A]; split_ifs <;> linarith
      · have he : j=i-1 ∨ j=i ∨ j=i+1 := by omega
        rcases he with he|he|he <;> subst j <;> simp only [A,F,K,ite_eq_right hh] <;> split_ifs <;> first | omega | linarith
    have h := Finset.sum_le_sum (fun j (_ : j∈J) => H j)
    simp only [Finset.sum_add_distrib] at h
    linarith only [h,hA (i-1) J,hA i J,hA (i+1) J,HF0.1 i J]
  refine ⟨hr,?_⟩
  intro j I
  have hsym (i : ℤ) : K i j=K j i := by
    have he : (i-j).natAbs=(j-i).natAbs := by omega
    simp only [K,he]
  exact (Finset.sum_congr rfl (fun i _ => hsym i)).le.trans (hr j I)

/-- One finite Schur call on a real L² partition. Both mass identities are
proved for the actual indicator blocks before the Schur inequality is used. -/
theorem cell_partition_operator_schur (J : Finset ℤ) (S : ℤ → Set ℝ)
    (hm : ∀ j,MeasurableSet (S j)) (hd : Pairwise (Disjoint on S))
    (hc : ∀ᵐ x ∂cellMeasure,∃ j∈J,x∈S j)
    (U : CellL2 →L[ℝ] CellL2) (K : ℤ → ℤ → ℝ) (R : ℝ) (hR : 0≤R)
    (hK : ∀ i j,0≤K i j)
    (hrow : ∀ i,∑ j∈J,K i j≤R) (hcol : ∀ j,∑ i∈J,K i j≤R)
    (hblock : ∀ i j (p : CellL2),(∀ᵐ x ∂cellMeasure,x∉S j → p x=0) →
      ‖cellBlock (S i) (hm i) (U p)‖≤K i j*‖p‖) : ‖U‖≤R := by
  apply U.opNorm_le_bound hR
  intro p
  let u := fun j => cellBlock (S j) (hm j) p
  obtain ⟨HP,HM⟩ := cell_finite_partition J S hm hd hc p
  obtain ⟨_,HN⟩ := cell_finite_partition J S hm hd hc (U p)
  have hu : U p=∑ j∈J,U (u j) := by rw [← HP,map_sum]
  have hs (j : ℤ) : ∀ᵐ x ∂cellMeasure,x∉S j → u j x=0 := by
    filter_upwards [cell_block_ae (S j) (hm j) p] with x hx hn
    exact hx.trans (Set.indicator_of_notMem hn _)
  have H := block_schur_fin J J K R R hR (fun j => ‖u j‖)
    (fun i => ‖cellBlock (S i) (hm i) (U p)‖) hK (by
      intro i _
      refine ⟨norm_nonneg _,?_⟩
      rw [hu,cell_block_finset_sum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => hblock i j (u j) (hs j)))) hrow hcol
  change (∑ i∈J,‖cellBlock (S i) (hm i) (U p)‖^2)≤
    (R*R)*(∑ j∈J,‖cellBlock (S j) (hm j) p‖^2) at H
  rw [HN,HM] at H
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR (norm_nonneg _))).mp
  nlinarith only [H]

theorem mother_grid_single_schur_raw (left d o L : ℝ) (hd : 0<d) (hL : 0<L)
    (U : CellL2 →L[ℝ] CellL2) (N : ℝ) (hN : 0≤N)
    (near : ∀ i j : ℤ,(i-j).natAbs≤1 → ∀ p : CellL2,
      (∀ᵐ x ∂cellMeasure,x∉motherGridCell left d o L j → p x=0) →
      ‖cellBlock (motherGridCell left d o L i) (mother_grid_cell_measurable ..) (U p)‖≤
        N*‖p‖)
    (far : ∀ i j : ℤ,2≤(i-j).natAbs → ∀ p : CellL2,
      (∀ᵐ x ∂cellMeasure,x∉motherGridCell left d o L j → p x=0) →
      ‖cellBlock (motherGridCell left d o L i) (mother_grid_cell_measurable ..) (U p)‖≤
        (1/2:ℝ)^((i-j).natAbs-1)*‖p‖) :
    ‖U‖≤3*N+6 := by
  let J := Finset.Icc ⌊(left-o)/L⌋ ⌊(left+d-o)/L⌋
  let K := fun i j : ℤ => if 2≤(i-j).natAbs then (1/2:ℝ)^((i-j).natAbs-1) else N
  obtain ⟨hdis,hcover⟩ := mother_grid_finite_partition left d o L hd hL
  have HC := half_near_far_clocks N hN
  have HK : ∀ i j,0≤K i j := by intro i j; dsimp only [K]; split_ifs <;> positivity
  have H := cell_partition_operator_schur J (motherGridCell left d o L)
    (mother_grid_cell_measurable left d o L) hdis hcover U K (3*N+6) (by positivity)
    HK (fun i => HC.1 i J) (fun j => HC.2 j J) (by
      intro i j p hp
      dsimp only [K]
      split_ifs with hh
      · exact far i j hh p hp
      · exact near i j (by omega) p hp)
  exact H

/-- The child logarithmic cost B retains coefficient one. Three near
neighbors and a single far-tail sum produce only one fixed window factor. -/
theorem mother_grid_single_schur (left d o L : ℝ) (hd : 0<d) (hL : 0<L)
    (U : CellL2 →L[ℝ] CellL2) (B C : ℝ) (hB : 0≤B) (hC : 0≤C)
    (near : ∀ i j : ℤ,(i-j).natAbs≤1 → ∀ p : CellL2,
      (∀ᵐ x ∂cellMeasure,x∉motherGridCell left d o L j → p x=0) →
      ‖cellBlock (motherGridCell left d o L i) (mother_grid_cell_measurable ..) (U p)‖≤
        (Real.exp B+C)*‖p‖)
    (far : ∀ i j : ℤ,2≤(i-j).natAbs → ∀ p : CellL2,
      (∀ᵐ x ∂cellMeasure,x∉motherGridCell left d o L j → p x=0) →
      ‖cellBlock (motherGridCell left d o L i) (mother_grid_cell_measurable ..) (U p)‖≤
        (1/2:ℝ)^((i-j).natAbs-1)*‖p‖) :
    ‖U‖≤(9+3*C)*Real.exp B := by
  have H := mother_grid_single_schur_raw left d o L hd hL U (Real.exp B+C)
    (add_nonneg (Real.exp_pos _).le hC) near far
  have he : 1≤Real.exp B := Real.one_le_exp_iff.mpr hB
  have hc := mul_nonneg hC (sub_nonneg.mpr he)
  nlinarith only [H,he,hc]

end KS.Stability
