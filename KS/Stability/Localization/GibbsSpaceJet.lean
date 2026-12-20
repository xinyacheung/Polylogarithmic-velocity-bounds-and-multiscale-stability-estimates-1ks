import KS.Stability.Localization.PhysicalSmoothSpaceSlots
import KS.Stability.Localization.PhysicalSmoothHeightContinuity
import KS.Stability.Localization.PhysicalContinuousTimeSlot
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Finite spatial jets are jointly continuous on the receiver. The
spatial derivative is genuine on each physical time slice, at every x. -/
def GibbsSpaceJet (I J : Set ℝ) : ℕ→(ℝ→ℝ→ℝ)→Prop
  | 0,f => ContinuousOn (Function.uncurry f) (I ×ˢ J)
  | n+1,f => ContinuousOn (Function.uncurry f) (I ×ˢ J) ∧ ∃ g : ℝ→ℝ→ℝ,
      (∀ t∈I,∀ x,HasDerivAt (f t) (g t x) x) ∧ GibbsSpaceJet I J n g
namespace GibbsSpaceJet
variable {I J : Set ℝ} {f g : ℝ→ℝ→ℝ} {n : ℕ}
theorem cont (F : GibbsSpaceJet I J n f) : ContinuousOn (Function.uncurry f) (I ×ˢ J) := by
  cases n with
  | zero => exact F
  | succ n => exact F.1
theorem lower (F : GibbsSpaceJet I J (n+1) f) : GibbsSpaceJet I J n f := by
  induction n generalizing f with
  | zero => exact F.1
  | succ n ih =>
    obtain ⟨cf,h,dh,jh⟩ := F
    exact ⟨cf,h,dh,ih jh⟩
theorem add (F : GibbsSpaceJet I J n f) (G : GibbsSpaceJet I J n g) :
    GibbsSpaceJet I J n (fun t x => f t x+g t x) := by
  induction n generalizing f g with
  | zero => exact F.cont.add G.cont
  | succ n ih =>
    obtain ⟨cf,u,du,ju⟩ := F
    obtain ⟨cg,v,dv,jv⟩ := G
    exact ⟨cf.add cg,fun t x => u t x+v t x,fun t ht x => (du t ht x).add (dv t ht x),ih ju jv⟩
theorem mul (F : GibbsSpaceJet I J n f) (G : GibbsSpaceJet I J n g) :
    GibbsSpaceJet I J n (fun t x => f t x*g t x) := by
  induction n generalizing f g with
  | zero => exact F.cont.mul G.cont
  | succ n ih =>
    obtain ⟨cf,u,du,ju⟩ := F
    obtain ⟨cg,v,dv,jv⟩ := G
    exact ⟨cf.mul cg,fun t x => u t x*g t x+f t x*v t x,fun t ht x => (du t ht x).mul (dv t ht x),
      (ih ju (lower ⟨cg,v,dv,jv⟩)).add (ih (lower ⟨cf,u,du,ju⟩) jv)⟩
theorem exp (F : GibbsSpaceJet I J n f) : GibbsSpaceJet I J n (fun t x => Real.exp (f t x)) := by
  induction n generalizing f with
  | zero => exact Real.continuous_exp.comp_continuousOn F.cont
  | succ n ih =>
    obtain ⟨cf,u,du,ju⟩ := F
    refine ⟨Real.continuous_exp.comp_continuousOn cf,fun t x => Real.exp (f t x)*u t x,fun t ht x => (du t ht x).exp,?_⟩
    exact (ih (lower ⟨cf,u,du,ju⟩)).mul ju
theorem of_slots (G : ℕ→ℝ→ℝ→ℝ) (c : ∀ i≤n,ContinuousOn (Function.uncurry (G i)) (I ×ˢ J))
    (d : ∀ i<n,∀ t∈I,∀ x,HasDerivAt (G i t) (G (i+1) t x) x) : GibbsSpaceJet I J n (G 0) := by
  induction n generalizing G with
  | zero => exact c 0 le_rfl
  | succ n ih =>
    exact ⟨c 0 (by omega),G 1,d 0 (by omega),ih (fun i => G (i+1))
      (fun i hi => c _ (by omega)) (fun i hi => d (i+1) (by omega))⟩
theorem canonical (F : GibbsSpaceJet I J n f) :
    (∀ i≤n,ContinuousOn (fun z : ℝ×ℝ => iteratedDeriv i (f z.1) z.2) (I ×ˢ J)) ∧
    ∀ i<n,∀ t∈I,∀ x,HasDerivAt (iteratedDeriv i (f t)) (iteratedDeriv (i+1) (f t) x) x := by
  induction n generalizing f with
  | zero =>
    refine ⟨?_,fun i hi => by omega⟩
    intro i hi
    have := Nat.eq_zero_of_le_zero hi
    simpa only [this,iteratedDeriv_zero,Function.uncurry_def] using F.cont
  | succ n ih =>
    obtain ⟨cf,g,dg,jg⟩ := F
    obtain ⟨cg,der⟩ := ih jg
    have eq (t : ℝ) (ht : t∈I) : deriv (f t)=g t := funext (fun x => (dg t ht x).deriv)
    constructor
    · intro i hi
      cases i with
      | zero => simpa only [Function.uncurry_def,iteratedDeriv_zero] using cf
      | succ i =>
        apply (cg i (by omega)).congr
        intro z hz
        change iteratedDeriv (i+1) (f z.1) z.2=iteratedDeriv i (g z.1) z.2
        rw [iteratedDeriv_succ',eq z.1 hz.1]
    · intro i hi t ht x
      cases i with
      | zero => simpa only [Nat.zero_add,iteratedDeriv_zero,iteratedDeriv_one,eq t ht] using dg t ht x
      | succ i =>
        simpa only [iteratedDeriv_succ' (n:=i) (f:=f t),iteratedDeriv_succ' (n:=i+1) (f:=f t),eq t ht] using der i (by omega) t ht x
end GibbsSpaceJet
end KS.Stability
