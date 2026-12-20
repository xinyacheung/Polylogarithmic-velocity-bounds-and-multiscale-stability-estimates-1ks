import KS.Stability.JointWalls.ProtectedNativePair
import KS.Stability.JointWalls.NativeChildSlots
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Every point of the clamped child satisfies the inherited mother domain
and its new receiver's moving strip on the entire closed time interval. -/
theorem joint_wall_pair_inheritance {φ : H1} {hφ} {m : ℕ} (L D : Fin m → ℝ → ℝ) (mother : Fin m)
    {a b base vm ℓ k : ℝ} {i : ℤ} (Q : StoppedGridPair φ hφ L D mother a b base vm ℓ k i)
    {s x : ℝ} (hs : s∈Icc a b) (hx : x∈Icc (L Q.child s) (L Q.child s+D Q.child s)) :
    x∈Icc (L mother s) (L mother s+D mother s) ∧
      |x-(base+(i:ℝ)*ℓ+ℓ/2+vm*b+Q.u*(s-b))|≤3*Q.W := by
  obtain ⟨hl,hr⟩:=Q.clip s hs
  have lower:=hx.1
  have upper:=hx.2
  rw [hl] at lower
  rw [hr] at upper
  obtain ⟨lm,lc⟩:=max_le_iff.mp lower
  obtain ⟨rm,rc⟩:=le_min_iff.mp upper
  exact ⟨⟨lm,rm⟩,abs_le.mpr ⟨by linarith only [lc],by linarith only [rc]⟩⟩

/-- Append a true receiving layer to its finite physical ancestry while
retaining all closed-time and spatial qualifications on the new domain. -/
theorem joint_wall_child_domain_ancestry {φ : H1} {hφ} {n : ℕ} {d α : ℝ} (V : ℕ → ℝ)
    (p : (i : Fin (n+1)) → HLProtectedReceiver φ hφ (V i.val) d α)
    (c : HLProtectedReceiver φ hφ (V (n+1)) d α)
    (a b : ℝ) (L D : ℝ → ℝ)
    (time : ∀ i,Icc a b⊆Icc (p i).start (p i).finish) (childTime : Icc a b⊆Icc c.start c.finish)
    (space : ∀ i s,s∈Icc a b → ∀ x∈Icc (L s) (L s+D s), |x-(p i).center s|≤3*(p i).width)
    (childSpace : ∀ s∈Icc a b,∀ x∈Icc (L s) (L s+D s), |x-c.center s|≤3*c.width) :
    ∃ p' : (i : Fin (n+2)) → HLProtectedReceiver φ hφ (V i.val) d α,
      (∀ i,p' i.castSucc=p i) ∧ p' (Fin.last (n+1))=c ∧
      (fun i=>(p' i).layer)=Fin.snoc (α:=fun _=>PhysicalFiniteHeightLayer φ hφ) (fun i=>(p i).layer) c.layer ∧
      (∀ i,Icc a b⊆Icc (p' i).start (p' i).finish) ∧
      ∀ i s,s∈Icc a b → ∀ x∈Icc (L s) (L s+D s), |x-(p' i).center s|≤3*(p' i).width := by
  let p':=(Fin.snoc (α:=fun i : Fin (n+2)=>HLProtectedReceiver φ hφ (V i.val) d α) p c)
  have old (i) : p' i.castSucc=p i:=Fin.snoc_castSucc ..
  have last : p' (Fin.last (n+1))=c:=Fin.snoc_last ..
  refine ⟨p',old,last,?_,?_,?_⟩
  · funext i
    induction i using Fin.lastCases with
    | last => rw [last,Fin.snoc_last]
    | cast i => rw [old,Fin.snoc_castSucc]
  · intro i
    induction i using Fin.lastCases with
    | last => rw [last];exact childTime
    | cast i => rw [old];exact time i
  · intro i
    induction i using Fin.lastCases with
    | last => rw [last];exact childSpace
    | cast i => rw [old];exact space i
end KS.Stability