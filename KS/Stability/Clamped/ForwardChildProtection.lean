import KS.Stability.Clamped.ForwardChildCollar
import KS.Stability.Clamped.ReverseActualAncestorProtection
import KS.Stability.Estimates.ProtectedActualFootError
import KS.Stability.JointWalls.TrueFootCharge
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- A nested forward leaf inherits actual closed layer windows, real
material domains, the protected local past, and the same two foot bounds.
There is no enlargement of E₀ for the child. -/
theorem actual_forward_child_protected_domains {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (cert : ∀ i,ObservedAncestorProtection (j i))
    (s T lc dc vc ec lm dm vm em V E₀ : ℝ)
    (wide : ∀ r∈Icc 0 T,0<dc+ec*r ∧ 0<dm+em*r)
    (nest : ∀ r∈Icc 0 T,lm+vm*r≤lc+vc*r ∧
        lc+vc*r+(dc+ec*r)≤lm+vm*r+(dm+em*r)) :
    let rectangles := fun a b c d : ℝ =>
      0<a ∧ a≤b ∧ (∀ i t,t∈Icc a b → t∈Icc (j i).a (j i).b) ∧
      (∀ i t,t∈Icc a b → ∀ x∈Icc c d,
        x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈Ioo ((j i).u+4*(j i).age*((j i).L:ℝ))
          ((j i).v-4*(j i).age*((j i).L:ℝ)))
    let collar := fun X : ℝ × ℝ → ℝ × ℝ =>
      ∀ a h,0<a → a<h → h<T → ∃ a₀ b₀ c₀ d₀ A B δ : ℝ,
        rectangles a₀ b₀ c₀ d₀ ∧ A<a ∧ h<B ∧ 0<δ ∧
        MapsTo X (Icc A B ×ˢ Icc (-δ) (1+δ)) (Ioo a₀ b₀ ×ˢ Ioo c₀ d₀)
    let dom := fun X : ℝ × ℝ → ℝ × ℝ =>
      ∀ r∈Ioo (0:ℝ) T,∀ y∈Ioo (0:ℝ) 1,∀ i,X (r,y)∈(cert i).domain 0 0
    let past := fun t x =>
      (∃ p₀,ProtectedActualFootPast φ hφ p₀ t x V) ∧ ∀ i,
        let z := x-(j i).speed*(t-(j i).epoch)
        |physicalKSHeightLinearTerm φ hφ t ((j i).finiteLeft t z+(j i).speed*(t-(j i).epoch))|≤E₀ ∧
        |physicalKSHeightLinearTerm φ hφ t ((j i).finiteRight t z+(j i).speed*(t-(j i).epoch))|≤E₀
    collar (ancestorReverseChart s T lm dm vm em) →
    dom (ancestorReverseChart s T lm dm vm em) →
    (∀ r∈Ioo (0:ℝ) T,∀ x∈Ioo (lm+vm*(T-r)) (lm+vm*(T-r)+(dm+em*(T-r))),
      past (s+T-r) x) →
    collar (ancestorForwardChart s lc dc vc ec) ∧
    dom (ancestorForwardChart s lc dc vc ec) ∧
    ∀ r∈Ioo (0:ℝ) T,∀ x∈Ioo (lc+vc*r) (lc+vc*r+(dc+ec*r)),past (s+r) x := by
  intro rectangles collar dom past giveC giveD giveP
  have reflect (r : ℝ) (hr : r∈Ioo 0 T) : T-r∈Ioo 0 T := ⟨sub_pos.mpr hr.2,by linarith only [hr.1]⟩
  refine ⟨?_,?_,?_⟩
  · intro a h ha hah ht
    obtain ⟨a₀,b₀,c₀,d₀,A,B,δ,rect,hA,hB,hδ,cover⟩ := giveC (T-h) (T-a)
      (sub_pos.mpr ht) (sub_lt_sub_left hah T) (by linarith)
    obtain ⟨a',b',ha',hb',cover'⟩ := actual_forward_child_collar_from_reverse_mother
      s T lc dc vc ec lm dm vm em a h A B δ ha ht hA hB hδ wide nest cover
    exact ⟨a₀,b₀,c₀,d₀,a',b',δ,rect,ha',hb',hδ,cover'⟩
  · intro r hr y hy i
    obtain ⟨z,hz,eq⟩ := actual_forward_child_interior_from_reverse_mother
      s T lc dc vc ec lm dm vm em r y (wide r (mem_Icc_of_Ioo hr)) (nest r (mem_Icc_of_Ioo hr)) hy
    rw [←eq]
    exact giveD (T-r) (reflect r hr) z hz i
  · intro r hr x hx
    have H := nest r (mem_Icc_of_Ioo hr)
    have G := giveP (T-r) (reflect r hr)
    rw [show (T-(T-r))=r by ring,show s+T-(T-r)=s+r by ring] at G
    exact G x ⟨H.1.trans_lt hx.1,hx.2.trans_le H.2⟩

end KS.Stability
