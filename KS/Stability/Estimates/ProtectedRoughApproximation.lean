import KS.Stability.Estimates.SmoothCollarPullback
import KS.Stability.Estimates.CanonicalRoughTest
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
theorem protected_rough_approximation {A a b B d : ℝ} (ha : A<a) (hab : a≤b) (hb : b<B) (hd : 0<d)
    (q q₁ : TestPlane → ℝ) (Kx Kxx Kt : ℝ≥0)
    (hq : ContinuousOn q (Icc A B ×ˢ Icc (-d) (1+d)))
    (hs : ContinuousOn q₁ (Icc A B ×ˢ Icc (-d) (1+d)))
    (hx : ∀ t∈Icc A B,LipschitzOnWith Kx (fun y => q (t,y)) (Icc (-d) (1+d)))
    (hxx : ∀ t∈Icc A B,LipschitzOnWith Kxx (fun y => q₁ (t,y)) (Icc (-d) (1+d)))
    (ht : ∀ y∈Icc (-d) (1+d),LipschitzOnWith Kt (fun t => q (t,y)) (Icc A B))
    (hder : ∀ t∈Icc A B,∀ y∈Icc (-d) (1+d),HasDerivAt (fun z => q (t,z)) (q₁ (t,y)) y) :
    ∃ M : ℝ,Nonempty (FourSlotApproximation a b M ![q,planeY q,planeY (planeY q)] (planeT q)) := by
  obtain ⟨F,M,K,J,cf,cs,bf,fx,fxx,ft,eqy,eqt⟩ :=
    smooth_collar_pullback (ha.le.trans (hab.trans hb.le)) hd q q₁ Kx Kxx Kt hq hs hx hxx ht hder
  obtain ⟨N,⟨G⟩⟩ := canonical_rough_approximation a b F cf cs M bf K J Kt fx fxx ft
  have yc : ∀ᵐ y ∂cellMeasure,y∈Icc (0:ℝ) 1 := (ae_restrict_mem measurableSet_Ioc).mono (fun _ h => ⟨h.1.le,h.2⟩)
  have rc : ∀ᵐ r ∂volume.restrict (Ioc a b),r∈Ioo A B := (ae_restrict_mem measurableSet_Ioc).mono
    (fun _ h => ⟨ha.trans h.1,h.2.trans_lt hb⟩)
  have same (r : ℝ) (hr : r∈Icc A B) (y : ℝ) (hy : y∈Icc (0:ℝ) 1) (i : Fin 3) :
      ![F,planeY F,planeY (planeY F)] i (r,y)=![q,planeY q,planeY (planeY q)] i (r,y) := by
    have H := eqy r hr y hy
    fin_cases i
    · exact H.eq_of_nhds
    · exact H.deriv_eq
    · exact H.deriv.deriv_eq
  refine ⟨N,⟨G.j,G.w,G.continuous,G.time,G.space,G.bound,G.timeBound,?_,?_,?_⟩⟩
  · intro i
    filter_upwards [G.limit i,rc] with r h hr
    filter_upwards [h,yc] with y H hy
    rw [←same r ⟨hr.1.le,hr.2.le⟩ y hy i]
    exact H
  · filter_upwards [G.timeLimit,rc] with r h hr
    filter_upwards [h,yc] with y H hy
    have e : planeT F (r,y)=planeT q (r,y) := (eqt r hr y hy).deriv_eq
    rwa [←e]
  · intro r hr
    have h := G.ends r hr
    have mem : r∈Icc A B := by
      rcases hr with h|h
      · subst r; exact ⟨ha.le,hab.trans hb.le⟩
      · have : r=b := h; subst r; exact ⟨ha.le.trans hab,hb.le⟩
    refine ⟨h.1,?_⟩
    filter_upwards [h.2,yc] with y H hy
    rw [←same r mem y hy 0]
    exact H
end KS.Stability