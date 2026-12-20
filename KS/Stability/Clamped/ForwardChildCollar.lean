import KS.Stability.Clamped.ForwardAncestorAffineCollar
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Under affine interval inclusion the child normalized coordinate injects
into the mother coordinate with slope in [0,1]. It preserves the same
two-sided dimensionless collar. -/
theorem actual_forward_nested_normalized_collar
    (lc dc lm dm y δ : ℝ) (hdc : 0<dc) (hdm : 0<dm)
    (hl : lm≤lc) (hr : lc+dc≤lm+dm) (hδ : 0≤δ)
    (hy : y∈Icc (-δ) (1+δ)) :
    let z := (lc+dc*y-lm)/dm
    z∈Icc (-δ) (1+δ) ∧ lm+dm*z=lc+dc*y := by
  intro z
  have b : dc≤dm := by linarith only [hl,hr]
  have bd := mul_le_mul_of_nonneg_right b hδ
  have h₀ := mul_le_mul_of_nonneg_left hy.1 hdc.le
  have h₁ := mul_le_mul_of_nonneg_left hy.2 hdc.le
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply (le_div_iff₀ hdm).mpr
    nlinarith only [h₀,bd,hl]
  · apply (div_le_iff₀ hdm).mpr
    nlinarith only [h₁,bd,hr]
  · change lm+dm*((lc+dc*y-lm)/dm)=lc+dc*y
    field_simp [hdm.ne']
    ring

/-- A forward child can use a protected collar of the same mother viewed
in terminal age. Protection remains valid near the two actual time ends
because only compact interior intervals are used. -/
theorem actual_forward_child_collar_from_reverse_mother
    (s T lc dc vc ec lm dm vm em a h A B δ : ℝ)
    (ha : 0<a) (hh : h<T) (haA : A<T-h) (hBb : T-a<B) (hδ : 0<δ)
    (wide : ∀ r∈Icc 0 T,0<dc+ec*r ∧ 0<dm+em*r)
    (nest : ∀ r∈Icc 0 T,lm+vm*r≤lc+vc*r ∧
        lc+vc*r+(dc+ec*r)≤lm+vm*r+(dm+em*r))
    {S : Set (ℝ × ℝ)}
    (cover : MapsTo (ancestorReverseChart s T lm dm vm em)
      (Icc A B ×ˢ Icc (-δ) (1+δ)) S) :
    ∃ a' b' : ℝ,a'<a ∧ h<b' ∧ MapsTo (ancestorForwardChart s lc dc vc ec)
      (Icc a' b' ×ˢ Icc (-δ) (1+δ)) S := by
  let a' := max 0 (T-B)
  let b' := min T (T-A)
  refine ⟨a',b',max_lt ha (by linarith only [hBb]),lt_min hh (by linarith only [haA]),?_⟩
  rintro ⟨r,y⟩ ⟨hr,hy⟩
  have window : r∈Icc 0 T := ⟨(le_max_left ..).trans hr.1,hr.2.trans (min_le_left ..)⟩
  have age : T-r∈Icc A B :=
    ⟨by linarith only [hr.2.trans (min_le_right T (T-A))],
      by linarith only [(le_max_right 0 (T-B)).trans hr.1]⟩
  obtain ⟨yr,H⟩ := actual_forward_nested_normalized_collar _ _ _ _ y δ
    (wide r window).1 (wide r window).2 (nest r window).1 (nest r window).2 hδ.le hy
  let z := ((lc+vc*r)+(dc+ec*r)*y-(lm+vm*r))/(dm+em*r)
  have ex : ancestorReverseChart s T lm dm vm em (T-r,z)=
      ancestorForwardChart s lc dc vc ec (r,y) := by
    change (s+T-(T-r),lm+vm*(T-(T-r))+(dm+em*(T-(T-r)))*z)=
      (s+r,lc+vc*r+(dc+ec*r)*y)
    rw [show (T-(T-r))=r by ring,show s+T-(T-r)=s+r by ring]
    exact congrArg (Prod.mk (s+r)) H
  rw [←ex]
  exact cover ⟨age,yr⟩

/-- Interior child points inherit the mother's actual ancestor and past
membership. The equality is in physical space-time. -/
theorem actual_forward_child_interior_from_reverse_mother
    (s T lc dc vc ec lm dm vm em r y : ℝ)
    (wide : 0<dc+ec*r ∧ 0<dm+em*r)
    (nest : lm+vm*r≤lc+vc*r ∧ lc+vc*r+(dc+ec*r)≤lm+vm*r+(dm+em*r))
    (hy : y∈Ioo (0:ℝ) 1) :
    ∃ z∈Ioo (0:ℝ) 1,ancestorReverseChart s T lm dm vm em (T-r,z)=
      ancestorForwardChart s lc dc vc ec (r,y) := by
  let L := lc+vc*r
  let D := dc+ec*r
  let l := lm+vm*r
  let d := dm+em*r
  let z := (L+D*y-l)/d
  have xl : l<L+D*y := (show l≤L from nest.1).trans_lt (lt_add_of_pos_right _ (mul_pos wide.1 hy.1))
  have dw : D*y<D := by simpa only [mul_one] using mul_lt_mul_of_pos_left hy.2 wide.1
  have R : L+D≤l+d := nest.2
  have xr : L+D*y<l+d := by linarith only [dw,R]
  refine ⟨z,⟨div_pos (sub_pos.mpr xl) wide.2,(div_lt_iff₀ wide.2).mpr (by linarith only [xr])⟩,?_⟩
  have hd : d≠0 := wide.2.ne'
  have H : l+d*z=L+D*y := by
    dsimp only [z]
    field_simp [hd]
    ring
  change (s+T-(T-r),lm+vm*(T-(T-r))+(dm+em*(T-(T-r)))*z)=
    (s+r,lc+vc*r+(dc+ec*r)*y)
  rw [show (T-(T-r))=r by ring,show s+T-(T-r)=s+r by ring]
  exact congrArg (Prod.mk (s+r)) H

end KS.Stability
