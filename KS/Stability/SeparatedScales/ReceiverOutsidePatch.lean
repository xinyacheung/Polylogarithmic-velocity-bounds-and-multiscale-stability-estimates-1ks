import KS.Stability.SeparatedScales.ReceiverCoarse
import KS.Stability.SeparatedScales.ReceiverPatchCard
import KS.Stability.SeparatedScales.ReceiverStrongEvent
open Set
namespace KS.Stability

/-- Removal of the paid true-collision times gives actual isolation from
every other coarse centre and a genuine two-flank pressure sample. A
persistent isolated wave stays in this surviving branch. -/
theorem separated_scale_receiver_outside_patch (H : ℝ→ℝ→ℝ) (Y : ℤ→ℝ→ℝ)
    {I J : Finset ℤ} {m : ℕ} {u T S a b h D W w z R : ℝ} (uI : u∈Icc T S) (ww : w<W)
    (clean : ¬∃ x,receiverStrongFeet H T S a b h D u x ∧ m≤(J.filter (fun i=>Y i u=x)).card ∧
      ∃ j∈J.filter (fun k=>k%(m:ℤ)=0),0<abs (Y j u-x) ∧ |Y j u-x|<W)
    (patch : ∀ i∈I,|Y i u-z|≤R → i∈J ∧
      I.filter (fun k=>Y k u=Y i u)=J.filter (fun k=>Y k u=Y i u) ∧
      ∀ k∈I,|Y k u-Y i u|≤w → k∈J)
    (sample : ℤ→Prop)
    (hit : ∃ i∈I,i%(m:ℤ)=0 ∧ |Y i u-z|≤R ∧ m≤(I.filter (fun k=>Y k u=Y i u)).card ∧
      (∃ l∈Icc a b,∃ f∈Icc a b,D<f-l ∧
        (∀ y∈Icc a b,shallowForesightAction (H u) h (Y i u) l≤shallowForesightAction (H u) h (Y i u) y) ∧
        ∀ y∈Icc a b,shallowForesightAction (H u) h (Y i u) f≤shallowForesightAction (H u) h (Y i u) y) ∧
      ((∃ k∈I,k%(m:ℤ)=0 ∧ 0<abs (Y k u-Y i u) ∧ |Y k u-Y i u|≤w) ∨ sample i)) :
    ∃ i∈J,i%(m:ℤ)=0 ∧ |Y i u-z|≤R ∧ m≤(J.filter (fun k=>Y k u=Y i u)).card ∧
      receiverStrongFeet H T S a b h D u (Y i u) ∧
      (∀ k∈I,k%(m:ℤ)=0 → Y k u=Y i u ∨ w< |Y k u-Y i u|) ∧ sample i := by
  classical
  obtain ⟨i,ii,co,nr,fib,⟨l,hl,f,hf,span,left,right⟩,branch⟩:=hit
  obtain ⟨iJ,same,loc⟩:=patch i ii nr
  rw [same] at fib
  have strong : receiverStrongFeet H T S a b h D u (Y i u):=⟨uI,l,hl,f,hf,span.le,left,right⟩
  have no (k : ℤ) (ki : k∈I) (km : k%(m:ℤ)=0) (pos : 0<abs (Y k u-Y i u)) (near : |Y k u-Y i u|≤w) : False :=
    clean ⟨Y i u,strong,fib,k,Finset.mem_filter.mpr ⟨loc k ki near,km⟩,pos,near.trans_lt ww⟩
  refine ⟨i,iJ,co,nr,fib,strong,?_,?_⟩
  · intro k ki km
    by_cases tied : Y k u=Y i u
    · exact Or.inl tied
    exact Or.inr (lt_of_not_ge (no k ki km (abs_pos.mpr (sub_ne_zero.mpr tied))))
  · rcases branch with ⟨k,ki,km,pos,near⟩|ok
    · exact (no k ki km pos near).elim
    · exact ok

end KS.Stability
