import KS.Stability.Clamped.FiniteBasis
open Set MeasureTheory
open scoped NNReal ContDiff
namespace KS.Stability

structure PhysicalSection (T : ℝ≥0) where
  n : ℕ
  z : Fin n → CellL2
  b : Fin n → ℝ → ℝ
  X : ℝ → Fin n → ℝ
  rep : ∀ i,ClampedRep (z i) (b i)
  ortho : Orthonormal ℝ z

noncomputable def PhysicalSection.path {T : ℝ≥0} (P : PhysicalSection T)
    (t : ℝ) : CellL2 := ∑ i,P.X t i • P.z i

theorem physical_finite_test_evolution {T : ℝ≥0} (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (hs : 0 < s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0 < d t)
    (v e M : ℝ) (hM : ∀ t : TimeInterval T,∀ y ∈ Icc (0:ℝ) 1,
      deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y) ≤ M)
    (f : CellL2) (S : Finset CellL2) (hS : ∀ x ∈ S,x ∈ clampedSubspace) :
    ∃ P : PhysicalSection T,
      (∀ x ∈ S,∃ c : Fin P.n → ℝ, x=∑ i,c i • P.z i) ∧
      (∀ x ∈ S,inner ℝ (P.path 0) x = inner ℝ f x) ∧
      (∀ t : TimeInterval T,∀ i,HasDerivAt (fun r => P.X r i)
        (∑ j,(clampedEntry d hd (pulledPhysicalSlope φ hφ s hs l d) v e
          (P.b j) (P.b i) (P.rep j).1 (P.rep i).1) t*P.X t.val j) t.val) ∧
      ∀ t : TimeInterval T, Real.exp (-(1+M)*t.val)*‖P.path t.val‖^2 +
        (∫ r in (0:ℝ)..t.val, Real.exp (-(1+M)*r)*
          ((d (projIcc 0 T.val T.property r))⁻¹^4 *
            ∫ y in (0:ℝ)..1,(∑ i,P.X (projIcc 0 T.val T.property r).val i*iteratedDeriv 2 (P.b i) y)^2)) ≤ ‖f‖^2 := by
  obtain ⟨n,b,z,hb,hG,hspan⟩ := clamped_finite_test_basis S hS
  have ho : Orthonormal ℝ z := orthonormal_iff_ite.mpr (fun i j => by
    rw [real_inner_comm,cell_inner_from_reps (hb j).2.2.2.2.2 (hb i).2.2.2.2.2]; exact hG i j)
  let c := fun i => inner ℝ (z i) f
  obtain ⟨X,h0,hX,hEnergy⟩ := physical_galerkin_uniform_energy φ hφ s hs l d hd v e b
    (fun i => (hb i).1) (fun i => (hb i).2.1) (fun i => (hb i).2.2.1) hG M hM c
  let P : PhysicalSection T := ⟨n,z,b,X,hb,ho⟩
  refine ⟨P,hspan,?_,hX,?_⟩
  · intro x hx
    obtain ⟨w,rfl⟩ := hspan x hx
    simp only [inner_sum,real_inner_smul_right]
    apply Finset.sum_congr rfl
    intro i _
    change w i * inner ℝ (∑ j,X 0 j • z j) (z i) = _
    rw [h0,ho.inner_left_fintype]; exact congrArg (fun u : ℝ => w i*u) (real_inner_comm f (z i))
  · intro t
    have H := hEnergy t
    have hn : ‖P.path t.val‖^2 = ∑ i,(X t.val i)^2 := by
      rw [← real_inner_self_eq_norm_sq]
      simpa only [PhysicalSection.path,P,sq,conj_trivial] using ho.inner_sum (X t.val) (X t.val) Finset.univ
    rw [hn]
    refine H.trans ?_
    simpa only [c,Real.norm_eq_abs,sq_abs] using ho.sum_inner_products_le (s := Finset.univ) f

end KS.Stability