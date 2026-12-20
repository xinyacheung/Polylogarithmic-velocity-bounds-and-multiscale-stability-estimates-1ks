import KS.Stability.Reverse.ActualWindowSlice
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem reverse_actual_wall_from_map {n : ℕ} {T : ℝ≥0} {φ : H1} {hφ}
    (s v e : ℝ)
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (left width : ℝ) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (hl : ∀ t,l t=left+v*t.val) (hwidth : ∀ t,d t=width+e*t.val)
    (a₀ b₀ c₀ d₀ : ℝ) (ha₀ : 0<a₀) (_hab₀ : a₀≤b₀)
    (htI : ∀ i t,t∈Icc a₀ b₀ → t∈Icc (j i).a (j i).b)
    (hBuf : ∀ i t,t∈Icc a₀ b₀ → ∀ x∈Icc c₀ d₀,
      x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ))
          ((j i).v-4*(j i).age*((j i).L:ℝ)))
    (a h : ℝ) (ha : 0≤a) (_hah : a≤h) (ht : h<T.val)
    (A B δ : ℝ) (hAa : A<a) (hhB : h<B) (hδ : 0<δ)
    (hMap : MapsTo (ancestorReverseChart s T.val left width v e)
      (Icc A B ×ˢ Icc (-δ) (1+δ)) (Ioo a₀ b₀ ×ˢ Ioo c₀ d₀))
    (r : ℝ) (hr : r∈Ioc a h) :
    let t := s+T.val-r
    let l₀ := left+v*(T.val-r)
    let w := width+e*(T.val-r)
    0<t ∧ 0<w ∧ (∀ i,t∈Icc (j i).a (j i).b) ∧
      (∀ i x,x∈Icc l₀ (l₀+w) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) := by
  let time := fun r : ℝ => s+T.val-r
  let X₀ := fun r : ℝ => left+v*(T.val-r)
  let w := fun r : ℝ => width+e*(T.val-r)
  let u := projIcc 0 T.val T.property r
  let t := timeReverse T u
  have rt : r∈Icc 0 T.val := ⟨le_trans ha hr.1.le,le_trans hr.2 ht.le⟩
  have tm : t.val=T.val-r := by
    change T.val-(projIcc 0 T.val T.property r).val=T.val-r
    rw [congrArg Subtype.val (projIcc_of_mem T.property rt)]
  have et : s+t.val=time r := by dsimp only [time];rw [tm];ring
  have wd : d t=w r := (hwidth t).trans (by rw [tm])
  have le : l t=X₀ r := (hl t).trans (by rw [tm])
  have xr (y : ℝ) (hy : y∈Icc (0:ℝ) 1) :
      (s+t.val,l t+d t*y)∈Ioo a₀ b₀ ×ˢ Ioo c₀ d₀ := by
    have H := hMap (x := (r,y)) ⟨⟨(hAa.trans hr.1).le,hr.2.trans hhB.le⟩,
      ⟨by linarith [hy.1],by linarith [hy.2]⟩⟩
    change (time r,X₀ r+w r*y)∈_ at H
    simpa only [et,le,wd] using H
  have ti := mem_Icc_of_Ioo (xr 0 (by constructor <;> norm_num)).1
  have buf (i : Fin n) (x : ℝ) (hx : x∈Icc (l t) (l t+d t)) : x+0*(s+t.val-0)-(j i).speed*(s+t.val-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)) := by
    have y₁ : (x-l t)/d t∈Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hx.1) (hd t).le,
      (div_le_iff₀ (hd t)).mpr (by linarith [hx.2])⟩
    have inx := (xr _ y₁).2
    rw [show l t+d t*((x-l t)/d t)=x by field_simp [(hd t).ne'];ring] at inx
    exact hBuf i _ ti x (mem_Icc_of_Ioo inx)
  have tpos : 0<s+t.val := ha₀.trans_le ti.1
  have C : 0<s+t.val ∧ 0<d t ∧ (∀ i,s+t.val∈Icc (j i).a (j i).b) ∧
    (∀ i x,x∈Icc (l t) (l t+d t) → x+0*(s+t.val-0)-(j i).speed*(s+t.val-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) :=
    ⟨tpos,hd t,fun i => htI i _ ti,buf⟩
  rw [et,wd,le] at C
  exact C
end KS.Stability
