import KS.Stability.Estimates.ProtectedRoughApproximation
import KS.Stability.Clamped.ReverseActualPlaneRoughTest

open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability

private theorem bounded_product_on {S : Set ℝ} {f g : ℝ → ℝ} {K J A B : ℝ≥0}
    (hf : LipschitzOnWith K f S) (hg : LipschitzOnWith J g S)
    (hA : ∀ x∈S,|f x|≤A) (hB : ∀ x∈S,|g x|≤B) :
    LipschitzOnWith (K*B+A*J) (fun x => f x*g x) S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq]
  have F := hf.dist_le_mul x hx y hy
  have G := hg.dist_le_mul x hx y hy
  rw [Real.dist_eq] at F G
  calc
    |f x*g x-f y*g y| = |(f x-f y)*g x+f y*(g x-g y)| := by congr 1; ring
    _ ≤ |(f x-f y)*g x|+|f y*(g x-g y)| := abs_add_le ..
    _ ≤ ((K:ℝ)*dist x y)*B+A*((J:ℝ)*dist x y) := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul F (hB x hx) (abs_nonneg _) (by positivity))
        (mul_le_mul (hA y hy) G (abs_nonneg _) A.property)
    _ = _ := by push_cast; ring

/-- Exponentiation preserves precisely the protected regularity required
by the four-slot construction. No time derivative of the spatial slope
and no continuous second derivative are imposed. -/
theorem reverse_exp_collar_approximation
    {A a b B δ : ℝ} (ha : A<a) (hab : a≤b) (hb : b<B) (hδ : 0<δ)
    (F Fx : TestPlane → ℝ) (Kxx Kt : ℝ≥0)
    (hF : ContinuousOn F (Icc A B ×ˢ Icc (-δ) (1+δ)))
    (hFx : ContinuousOn Fx (Icc A B ×ˢ Icc (-δ) (1+δ)))
    (hxx : ∀ t∈Icc A B,LipschitzOnWith Kxx (fun y => Fx (t,y)) (Icc (-δ) (1+δ)))
    (ht : ∀ y∈Icc (-δ) (1+δ),LipschitzOnWith Kt (fun t => F (t,y)) (Icc A B))
    (hder : ∀ t∈Icc A B,∀ y∈Icc (-δ) (1+δ),HasDerivAt (fun z => F (t,z)) (Fx (t,y)) y) :
    let q := fun z => Real.exp (2*F z)
    ∃ M : ℝ,Nonempty (FourSlotApproximation a b M
      ![q,planeY q,planeY (planeY q)] (planeT q)) := by
  dsimp only
  let S := Icc A B ×ˢ Icc (-δ) (1+δ)
  let q := fun z : TestPlane => Real.exp (2*F z)
  let q₁ := fun z : TestPlane => 2*q z*Fx z
  have hc : ContinuousOn q S := Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hF)
  have hc₁ : ContinuousOn q₁ S := (continuousOn_const.mul hc).mul hFx
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn hc₁
  obtain ⟨Q,hQ⟩ := hS.exists_bound_of_continuousOn hc
  obtain ⟨X,hX⟩ := hS.exists_bound_of_continuousOn hFx
  obtain ⟨V,hV⟩ := hS.exists_bound_of_continuousOn (continuousOn_const.mul hF : ContinuousOn (fun z => 2*F z) S)
  let C₀ := C.toNNReal
  let Q₀ := Q.toNNReal
  let X₀ := X.toNNReal
  have hdq (t : ℝ) (ht : t∈Icc A B) (y : ℝ) (hy : y∈Icc (-δ) (1+δ)) :
      HasDerivAt (fun z => q (t,z)) (q₁ (t,y)) y := by
    convert ((hder t ht y hy).const_mul 2).exp using 1
    dsimp only [q,q₁]
    ring
  have hqx (t : ℝ) (ht : t∈Icc A B) :
      LipschitzOnWith C₀ (fun y => q (t,y)) (Icc (-δ) (1+δ)) := by
    apply (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun y hy => (hdq t ht y hy).hasDerivWithinAt)
    intro y hy
    exact_mod_cast (hC (t,y) ⟨ht,hy⟩).trans (Real.le_coe_toNNReal C)
  have hqxx (t : ℝ) (ht : t∈Icc A B) :
      LipschitzOnWith (2*(C₀*X₀+Q₀*Kxx)) (fun y => q₁ (t,y)) (Icc (-δ) (1+δ)) := by
    have H := bounded_product_on (hqx t ht) (hxx t ht)
      (fun y hy => (hQ (t,y) ⟨ht,hy⟩).trans (Real.le_coe_toNNReal Q))
      (fun y hy => (hX (t,y) ⟨ht,hy⟩).trans (Real.le_coe_toNNReal X))
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have h := H.dist_le_mul x hx y hy
    rw [Real.dist_eq] at h ⊢
    change |2*q (t,x)*Fx (t,x)-2*q (t,y)*Fx (t,y)|≤_
    rw [show 2*q (t,x)*Fx (t,x)-2*q (t,y)*Fx (t,y)=
      2*(q (t,x)*Fx (t,x)-q (t,y)*Fx (t,y)) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by push_cast; ring)
  let E : NNReal := ⟨Real.exp V, (Real.exp_pos V).le⟩
  have hE : LipschitzOnWith E Real.exp (Icc (-V) V) := by
    apply (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun y _ => (Real.hasDerivAt_exp y).hasDerivWithinAt)
    intro y hy
    change |Real.exp y|≤Real.exp V
    rw [abs_of_pos (Real.exp_pos y)]
    exact Real.exp_le_exp.mpr hy.2
  have hqt (y : ℝ) (hy : y∈Icc (-δ) (1+δ)) :
      LipschitzOnWith (E*(2*Kt)) (fun t => q (t,y)) (Icc A B) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht' r hr'
    have hv (r : ℝ) (hr : r∈Icc A B) : 2*F (r,y)∈Icc (-V) V :=
      abs_le.mp (hV (r,y) ⟨hr,hy⟩)
    have H := hE.dist_le_mul (2*F (t,y)) (hv t ht') (2*F (r,y)) (hv r hr')
    have h := (ht y hy).dist_le_mul t ht' r hr'
    rw [Real.dist_eq,Real.dist_eq,←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at H
    rw [Real.dist_eq] at h
    apply H.trans
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num)) E.property).trans_eq (by
      change (E:ℝ)*(2*((Kt:ℝ)*dist t r))=((E:ℝ)*(2*(Kt:ℝ)))*dist t r
      ring)
  exact protected_rough_approximation ha hab hb hδ q q₁ C₀
    (2*(C₀*X₀+Q₀*Kxx)) (E*(2*Kt)) hc hc₁ hqx hqxx hqt hdq


end KS.Stability
