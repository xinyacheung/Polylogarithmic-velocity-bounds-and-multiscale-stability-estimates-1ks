import KS.Stability.JointWalls.ShallowEdgeWitness
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Each active terminal receiver with a near source carries one chart and
one genuine interior terminal witness. All other near sources for that
receiver reuse exactly that chart. Only one source is needed for width. -/
theorem joint_wall_active_receiver_index (l₀ d₀ o₀ l₁ d₁ o₁ ℓ : ℝ)
    (wide : 0<d₁) (hp : 0<ℓ) :
    let src:=motherGridIndices l₀ d₀ o₀ ℓ
    let dst:=motherGridIndices l₁ d₁ o₁ ℓ
    ∃ (m : ℕ) (I Z : Fin m → ℤ) (w : Fin m → ℝ),Function.Injective I ∧
      (∀ j,I j∈dst ∧ Z j∈src ∧ (I j-Z j).natAbs≤1 ∧ w j∈Ioo l₁ (l₁+d₁) ∧
        |(o₁+(I j:ℝ)*ℓ+ℓ/2)-w j|≤ℓ/2) ∧
      ∀ i∈dst,∀ z∈src,(i-z).natAbs≤1 → ∃! j,I j=i := by
  classical
  intro src dst
  let S:=dst.filter (fun i=>∃ z∈src,(i-z).natAbs≤1)
  let m:=Fintype.card {i // i∈S}
  let idx : Fin m ≃ {i // i∈S}:=(Fintype.equivFin _).symm
  let I:=fun j=>(idx j).val
  have membership (j : Fin m) : I j∈dst ∧ ∃ z∈src,(I j-z).natAbs≤1 :=
    Finset.mem_filter.mp (idx j).property
  choose Z source near using fun j=>(membership j).2
  choose w ins dist using fun j=>joint_wall_shallow_edge_witness l₁ d₁ o₁ ℓ (I j) wide hp (membership j).1
  have inj : Function.Injective I:=fun i j eqn=>idx.injective (Subtype.ext eqn)
  refine ⟨m,I,Z,w,inj,fun j=>⟨(membership j).1,source j,near j,ins j,dist j⟩,?_⟩
  intro i hi z hz hnear
  let a : {i // i∈S}:=⟨i,Finset.mem_filter.mpr ⟨hi,z,hz,hnear⟩⟩
  have image : I (idx.symm a)=i:=by dsimp only [I];rw [idx.apply_symm_apply]
  exact ⟨idx.symm a,image,fun j hj=>inj (hj.trans image.symm)⟩
end KS.Stability