import KS.Stability.FiniteIntervals.HLActualStoppedProtection
import KS.Stability.JointWalls.ChildDomainInheritance
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Each grid cell inherits all old true receivers on its mother wall.
The same physical protection and same E work for every chosen observation
speed within the current amplitude, including the mother's own speed. -/
theorem joint_wall_protected_grid_cells {κ d : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤d) (budget : 4+κ<d*(κ/2000)) :
    ∃ E : ℝ,0≤E ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {α : ℝ} {a n : ℕ} {M : ℝ}
    (A : Fin (a+1) → ℝ) (p : (i : Fin (a+1)) → HLProtectedReceiver φ hφ (A i) d α)
    (t : Fin (n+1) → ℝ) (T : Fin n → ℝ≥0)
    (U : (i : Fin n) → CanonicalWallCell φ hφ (t i.castSucc) (T i) M)
    (L D : ℝ → ℝ) (k : ℝ), (∀ i,1≤A i) → 0<t 0 → Monotone t →
    (∀ i,t i.castSucc+(T i).val=t i.succ) →
    (∀ i r,r∈Icc (0:ℝ) (T i).val → L (t i.castSucc+r)=(U i).l+(U i).v*r ∧ D (t i.castSucc+r)=(U i).d+(U i).e*r) →
    (∀ i,|(U i).v| * (T i).val≤1 ∧ |(U i).v+(U i).e| * (T i).val≤1) →
    (∀ s∈Icc (t 0) (t (Fin.last n)),0<D s) →
    (∀ i,Icc (t 0) (t (Fin.last n))⊆Icc (p i).start (p i).finish) →
    (∀ i s,s∈Icc (t 0) (t (Fin.last n)) → ∀ x∈Icc (L s) (L s+D s), |x-(p i).center s|≤3*(p i).width) →
    k^3=2*A (Fin.last a) → ∀ obs, |(p (Fin.last a)).layer.speed-obs|≤A (Fin.last a) → ∀ i,
      JointWallStoppedProtection (fun j=>(p j).layer) (fun j=>(p j).protection)
        (t i.castSucc) (T i).val (U i).l (U i).d (U i).v (U i).e obs (A (Fin.last a)) k E := by
  obtain ⟨E,ep,go⟩:=finite_HL_actual_stopped_protection hk hk₁ D1 budget
  refine ⟨E,ep,?_⟩
  intro φ hφ α a n M A p t T U L D k amp pos ord clock charts small wide times space cube obs near i
  have within (r : ℝ) (rr : r∈Icc (0:ℝ) (T i).val) : t i.castSucc+r∈Icc (t 0) (t (Fin.last n)):=
    ⟨(ord (Fin.zero_le _)).trans (le_add_of_nonneg_right rr.1),
      (add_le_add (le_refl _) rr.2).trans ((clock i).trans_le (ord (Fin.le_last _)))⟩
  apply go A p _ _ _ _ _ _ obs k amp (pos.trans_le (ord (Fin.zero_le _))) (T i).property _
    (small i).1 (small i).2 _ _ near cube
  · intro r rr;rw [←(charts i r rr).2];exact wide _ (within r rr)
  · intro j
    have l:=times j (show t i.castSucc∈Icc (t 0) (t (Fin.last n)) from ⟨ord (Fin.zero_le _),ord (Fin.le_last _)⟩)
    have h:=times j (within (T i).val ⟨(T i).property,le_rfl⟩)
    exact ⟨l.1,h.2⟩
  · intro j r rr x hx
    rw [←(charts i r rr).1,←(charts i r rr).2] at hx
    exact space j _ (within r rr) x hx
end KS.Stability