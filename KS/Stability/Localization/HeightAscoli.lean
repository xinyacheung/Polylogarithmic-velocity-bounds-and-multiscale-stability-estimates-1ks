import KS.Stability.Localization.StrongFourthAscoli
open Set Filter
open scoped Topology BoundedContinuousFunction
namespace KS.Stability
/-- Uniform compactness of normalized potentials from a sequence-independent
radius choice and the subsequent fixed-radius derivative budget. -/
theorem local_height_ascoli {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    (o : Z) (v : ℕ → Z → ℝ) (M W : ℝ) (mw : 0≤M)
    (diam : ∀ z,dist z o≤W) (base : ∀ n,v n o=0)
    (fee : ∀ ε>0,∃ K : ℝ,0≤K ∧ ∀ n x y,
      |v n x-v n y|≤ε+K*dist x y+Real.sqrt (dist x y)*M) :
    ∃ (H : Z →ᵇ ℝ) (sub : ℕ→ℕ),StrictMono sub ∧ TendstoUniformly (v ∘ sub) H atTop := by
  have equi : UniformEquicontinuous v := by
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hp
    obtain ⟨K,hK,pay⟩ := fee (ε/2) (by linarith)
    let f := fun u : ℝ => K*u+Real.sqrt u*M
    have c : Continuous f := (continuous_const.mul continuous_id).add (Real.continuous_sqrt.mul continuous_const)
    obtain ⟨δ,pd,small⟩ := (Metric.continuousAt_iff.mp (c.continuousAt (x:=0))) (ε/2) (by linarith)
    refine ⟨δ,pd,?_⟩
    intro x y near n
    have r := small (x:=dist x y) (by simpa only [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg] using near)
    simp only [f,Real.dist_eq,mul_zero,Real.sqrt_zero,zero_mul,add_zero,sub_zero] at r
    change |v n x-v n y|<ε
    linarith only [pay n x y,(le_abs_self _).trans_lt r]
  let V := fun n => BoundedContinuousFunction.mkOfCompact (⟨v n,(equi.uniformContinuous n).continuous⟩ : C(Z,ℝ))
  obtain ⟨K,hK,p⟩ := fee 1 zero_lt_one
  let B := 1+K*W+Real.sqrt W*M
  have cap (n : ℕ) (z : Z) : |V n z|≤B := by
    have P := p n z o
    rw [base n,sub_zero] at P
    exact P.trans (add_le_add (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left (diam z) hK))
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (diam z)) mw))
  let A := range V
  have ec : Equicontinuous (fun f : A => ((f.val : Z →ᵇ ℝ) : Z → ℝ)) := by
    apply UniformEquicontinuous.equicontinuous
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hp
    obtain ⟨δ,pd,small⟩ := Metric.uniformEquicontinuous_iff.mp equi ε hp
    refine ⟨δ,pd,?_⟩
    rintro x y near ⟨_,n,rfl⟩; exact small x y near n
  have compact := BoundedContinuousFunction.arzela_ascoli (Icc (-B) B) isCompact_Icc A
    (by rintro _ z ⟨n,rfl⟩; exact abs_le.mp (cap n z)) ec
  obtain ⟨H,_,sub,mono,con⟩ := compact.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  refine ⟨H,sub,mono,?_⟩
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp con
end KS.Stability