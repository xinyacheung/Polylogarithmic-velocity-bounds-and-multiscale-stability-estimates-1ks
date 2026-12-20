import KS.Stability.Clamped.ReverseAncestorAffineCollar
import KS.Stability.Clamped.ReverseFiniteAncestorRegularity

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

noncomputable def ancestorForwardChart (s l d v e : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (s+z.1,l+v*z.1+(d+e*z.1)*z.2)

noncomputable def actualAncestorForwardPotential {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (s l d v e : ℝ) (z : ℝ × ℝ) : ℝ :=
  ∑ i,(j i).observe 0 0 (ancestorForwardChart s l d v e z).2
    (ancestorForwardChart s l d v e z).1

noncomputable def actualAncestorForwardWeight {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (s l d v e : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.exp (2*(-actualAncestorForwardPotential j s l d v e z))

/-- The SAME actual finite weight on a true forward affine wall has
the collar regularity required for the rough-time test. The entire
collar image must stay in the declared positive-time protected box. -/
theorem actual_forward_ancestor_collar_approximation
    {n : ℕ} {φ : H1} {hφ} (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (s l d v e : ℝ) (a₀ b₀ c₀ d₀ : ℝ) (ha₀ : 0<a₀) (hab₀ : a₀≤b₀)
    (htI : ∀ i t,t∈Icc a₀ b₀ → t∈Icc (j i).a (j i).b)
    (hBuf : ∀ i t,t∈Icc a₀ b₀ → ∀ x∈Icc c₀ d₀,
      x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ))
          ((j i).v-4*(j i).age*((j i).L:ℝ)))
    {A a b B δ : ℝ} (ha : A<a) (hab : a≤b) (hb : b<B) (hδ : 0<δ)
    (hMap : MapsTo (ancestorForwardChart s l d v e)
      (Icc A B ×ˢ Icc (-δ) (1+δ)) (Ioo a₀ b₀ ×ˢ Ioo c₀ d₀)) :
    let q := actualAncestorForwardWeight j s l d v e
    ∃ M : ℝ,Nonempty (FourSlotApproximation a b M
      ![q,planeY q,planeY (planeY q)] (planeT q)) := by
  let F := fun t x => ∑ i,(j i).observe 0 0 x t
  let X := ancestorForwardChart s l d v e
  let D := fun r => d+e*r
  let H := actualAncestorForwardPotential j s l d v e
  let Hx := fun z : TestPlane => D z.1*deriv (F (X z).1) (X z).2
  have xc : Continuous X := by unfold X ancestorForwardChart; fun_prop
  have Fc : Continuous (Function.uncurry F) :=
    continuous_finsetSum _ (fun i _ => (j i).observe_joint_continuous 0 0)
  have Hc : Continuous H := Fc.comp xc
  obtain ⟨K,hK⟩ := finite_ancestor_rectangle_spatial j 0 0 a₀ b₀ c₀ d₀ ha₀ hab₀ htI hBuf
  have Ac := finite_ancestor_rectangle_slope_continuous j 0 0 a₀ b₀ c₀ d₀ ha₀ hab₀ htI hBuf
  have Hxc : ContinuousOn Hx (Icc A B ×ˢ Icc (-δ) (1+δ)) := by
    apply (show Continuous (fun z : TestPlane => D z.1) by unfold D; fun_prop).continuousOn.mul
    exact Ac.comp xc.continuousOn hMap
  have Dcont : Continuous D := by unfold D; fun_prop
  obtain ⟨Dmax,hDmax⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Dcont.continuousOn : ContinuousOn D (Icc A B))
  let Dc := Dmax.toNNReal
  have hDc (r : ℝ) (hr : r∈Icc A B) : |D r|≤Dc :=
    (hDmax r hr).trans (Real.le_coe_toNNReal Dmax)
  have HxL (r : ℝ) (hr : r∈Icc A B) :
      LipschitzOnWith (Dc^2*K) (fun y => Hx (r,y)) (Icc (-δ) (1+δ)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have mx := hMap (x := (r,x)) ⟨hr,hx⟩
    have my := hMap (x := (r,y)) ⟨hr,hy⟩
    have h := (hK (s+r) ⟨mx.1.1.le,mx.1.2.le⟩).2.dist_le_mul
      (X (r,x)).2 ⟨mx.2.1.le,mx.2.2.le⟩ (X (r,y)).2 ⟨my.2.1.le,my.2.2.le⟩
    rw [Real.dist_eq,Real.dist_eq] at h
    have eq : (X (r,x)).2-(X (r,y)).2=D r*(x-y) := by dsimp [X,ancestorForwardChart,D]; ring
    rw [eq,abs_mul] at h
    rw [Real.dist_eq,Real.dist_eq]
    change |D r*deriv (F (s+r)) (X (r,x)).2-D r*deriv (F (s+r)) (X (r,y)).2|≤_
    rw [←mul_sub,abs_mul]
    calc
      _ ≤ |D r| *((K:ℝ)*(|D r| *|x-y|)) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ ≤ (Dc:ℝ)*((K:ℝ)*((Dc:ℝ)*|x-y|)) := by gcongr <;> exact hDc r hr
      _ = _ := by push_cast; ring
  have Hd (r : ℝ) (hr : r∈Icc A B) (y : ℝ) (hy : y∈Icc (-δ) (1+δ)) :
      HasDerivAt (fun z => H (r,z)) (Hx (r,y)) y := by
    have m := hMap (x := (r,y)) ⟨hr,hy⟩
    have h := ((hK (s+r) ⟨m.1.1.le,m.1.2.le⟩).1
      (X (r,y)).2 ⟨m.2.1.le,m.2.2.le⟩).hasDerivAt
    have dx : HasDerivAt (fun x => l+v*r+(d+e*r)*x) (D r) y := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id y).const_mul (d+e*r)).const_add (l+v*r)
    convert h.comp y dx using 1 <;> dsimp only [H,Hx,F,X,ancestorForwardChart,D,actualAncestorForwardPotential,Function.comp_def]; ring
  obtain ⟨Kt,hKt⟩ := physicalFiniteObservedLayers_uniform_time_lipschitz j 0 0
  obtain ⟨Kx,hKx⟩ := finite_ancestor_global_space_lipschitz j
  let Vc : NNReal := ⟨|v|+|e| *(1+δ),by positivity⟩
  have Ht (y : ℝ) (hy : y∈Icc (-δ) (1+δ)) :
      LipschitzOnWith (Kt+Kx*Vc) (fun r => H (r,y)) (Icc A B) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro r hr t ht
    have h1 := (hKt (X (r,y)).2).dist_le_mul (s+r) (s+t)
    have h2 := (hKx (s+t)).dist_le_mul (X (r,y)).2 (X (t,y)).2
    have heq : |(s+r)-(s+t)|=|r-t| := by rw [show (s+r)-(s+t)=r-t by ring]
    have xeq : |(X (r,y)).2-(X (t,y)).2|=|v+e*y| *|r-t| := by
      rw [show (X (r,y)).2-(X (t,y)).2=(v+e*y)*(r-t) by dsimp [X,ancestorForwardChart]; ring,abs_mul]
    have yb : |y|≤1+δ := abs_le.mpr ⟨by linarith only [hy.1],hy.2⟩
    have vb : |v+e*y|≤Vc := (abs_add_le ..).trans (by
      rw [abs_mul]
      change |v|+|e| * |y|≤|v|+|e| *(1+δ)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left yb (abs_nonneg e)))
    rw [Real.dist_eq,Real.dist_eq,heq] at h1
    rw [Real.dist_eq,Real.dist_eq,xeq] at h2
    rw [Real.dist_eq,Real.dist_eq]
    change |F (s+r) (X (r,y)).2-F (s+t) (X (t,y)).2|≤_
    calc
      _ ≤ |F (s+r) (X (r,y)).2-F (s+t) (X (r,y)).2|+
          |F (s+t) (X (r,y)).2-F (s+t) (X (t,y)).2| := abs_sub_le _ _ _
      _ ≤ (Kt:ℝ)*|r-t|+(Kx:ℝ)*(|v+e*y| *|r-t|) := add_le_add h1 h2
      _ ≤ (Kt:ℝ)*|r-t|+(Kx:ℝ)*((Vc:ℝ)*|r-t|) := by gcongr
      _ = _ := by push_cast; ring
  exact reverse_exp_collar_approximation ha hab hb hδ (-H) (-Hx) (Dc^2*K) (Kt+Kx*Vc)
    Hc.continuousOn.neg Hxc.neg (fun t ht => (HxL t ht).neg)
    (fun y hy => (Ht y hy).neg) (fun t ht y hy => (Hd t ht y hy).neg)

end KS.Stability
