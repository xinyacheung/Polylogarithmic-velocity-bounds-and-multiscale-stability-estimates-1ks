import KS.Stability.Localization.HalfReceiverBurgersLimit
open Set MeasureTheory Filter
namespace KS.Stability
/-- Pull a physical test to the doubled chart, including the two time
faces and every wall derivative used by the signed energy estimate. -/
theorem local_half_receiver_test_jets (a b : ℝ)
    (K : ℕ→ℝ→ℝ→ℝ) (T : ℝ→ℝ→ℝ)
    (ck : ∀ i≤4,ContinuousOn (Function.uncurry (K i)) (Icc a b ×ˢ Icc (-(1/2):ℝ) (1/2)))
    (ct : ContinuousOn (Function.uncurry T) (Icc a b ×ˢ Icc (-(1/2):ℝ) (1/2)))
    (dx : ∀ i<4,∀ t∈Icc a b,∀ y∈Icc (-(1/2):ℝ) (1/2),HasDerivAt (K i t) (K (i+1) t y) y)
    (dt : ∀ t∈Icc a b,∀ y∈Icc (-(1/2):ℝ) (1/2),HasDerivAt (fun v => K 0 v y) (T t y) t)
    (wall : ∀ i<4,∀ t∈Icc a b,K i t (-(1/2))=0 ∧ K i t (1/2)=0)
    (face : ∀ y,K 0 b y=0 ∧ K 0 a y=0) :
    let S := fun i t y => (1/2:ℝ)^i*K i ((1/2)*t) ((1/2)*y)
    let V := fun t y => (1/2:ℝ)*T ((1/2)*t) ((1/2)*y)
    let R := Icc (2*a) (2*b) ×ˢ Icc (-1:ℝ) 1
    (∀ i≤4,ContinuousOn (Function.uncurry (S i)) R) ∧ ContinuousOn (Function.uncurry V) R ∧
    (∀ i<4,∀ t∈Icc (2*a) (2*b),∀ y∈Icc (-1:ℝ) 1,HasDerivAt (S i t) (S (i+1) t y) y) ∧
    (∀ t∈Icc (2*a) (2*b),∀ y∈Icc (-1:ℝ) 1,HasDerivAt (fun v => S 0 v y) (V t y) t) ∧
    (∀ i<4,∀ t∈Icc (2*a) (2*b),S i t (-1)=0 ∧ S i t 1=0) ∧
    (∀ y,S 0 (2*b) y=0 ∧ S 0 (2*a) y=0) := by
  intro S V R
  let f := fun z : ℝ×ℝ => ((1/2:ℝ)*z.1,(1/2:ℝ)*z.2)
  have cf : Continuous f := (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
  have time (t : ℝ) (ht : t∈Icc (2*a) (2*b)) : (1/2:ℝ)*t∈Icc a b := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have space (y : ℝ) (hy : y∈Icc (-1:ℝ) 1) : (1/2:ℝ)*y∈Icc (-(1/2):ℝ) (1/2) := ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  have mf : MapsTo f R (Icc a b ×ˢ Icc (-(1/2):ℝ) (1/2)) := fun z hz => ⟨time z.1 hz.1,space z.2 hz.2⟩
  refine ⟨fun i hi => continuousOn_const.mul ((ck i hi).comp cf.continuousOn mf),continuousOn_const.mul (ct.comp cf.continuousOn mf),?_,?_,?_,?_⟩
  · intro i hi t ht y hy
    have H := (((dx i hi _ (time t ht) _ (space y hy)).comp y ((hasDerivAt_id y).const_mul (1/2:ℝ))).const_mul ((1/2:ℝ)^i))
    convert H using 1 <;> simp [S,pow_succ]; ring
  · intro t ht y hy
    have H := (dt _ (time t ht) _ (space y hy)).comp t ((hasDerivAt_id t).const_mul (1/2:ℝ))
    convert H using 1 <;> simp [S,V,Function.comp_def]; ring
  · intro i hi t ht
    simpa [S] using And.intro (congrArg (fun z : ℝ => (1/2:ℝ)^i*z) (wall i hi _ (time t ht)).1) (congrArg (fun z : ℝ => (1/2:ℝ)^i*z) (wall i hi _ (time t ht)).2)
  · intro y
    simpa [S,show (1/2:ℝ)*(2*b)=b by ring,show (1/2:ℝ)*(2*a)=a by ring] using face ((1/2)*y)
end KS.Stability
