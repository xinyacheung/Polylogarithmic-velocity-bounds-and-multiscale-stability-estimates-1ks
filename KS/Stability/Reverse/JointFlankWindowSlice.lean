import KS.Stability.Reverse.JointFlankSliceGenerator
import KS.Stability.Reverse.JointFlankMaterialWindow
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem reverse_joint_flank_window_slice
    {n : ℕ} {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
    (W : ReverseClampedEvolution φ hφ s l d v e M f) (hs : 0<s) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs))
    (hbc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y=(v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      c t y=e/(2*d (timeReverse T t)))
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (cert : ∀ i,ObservedAncestorProtection (j i)) (left width : ℝ)
    (R : ℝ) (hR : 0<R) {K : ℝ} (hK : 0<K) {r₀ r₁ : ℝ}
    (h₀ : 0≤r₀) (h₁ : r₀<r₁) (hP : 0<1-3*r₁^4/20)
    (hl : ∀ t,l t=left+v*t.val) (hwidth : ∀ t,d t=width+e*t.val)
    (a₀ b₀ c₀ d₀ : ℝ) (ha₀ : 0<a₀) (hab₀ : a₀≤b₀) (hcd : c₀≤d₀)
    (htI : ∀ i t,t∈Icc a₀ b₀ → t∈Icc (j i).a (j i).b)
    (hBuf : ∀ i t,t∈Icc a₀ b₀ → ∀ x∈Icc c₀ d₀,
      x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ))
          ((j i).v-4*(j i).age*((j i).L:ℝ)))
    (a h : ℝ) (ha : 0≤a) (hah : a≤h) (ht : h<T.val)
    (A B δ : ℝ) (hAa : A<a) (hhB : h<B) (hδ : 0<δ)
    (hMap : MapsTo (ancestorReverseChart s T.val left width v e)
      (Icc A B ×ˢ Icc (-δ) (1+δ)) (Ioo a₀ b₀ ×ˢ Ioo c₀ d₀))
    (dom : ∀ r∈Ioc a h,∀ y∈Ioo (0:ℝ) 1,∀ i,ancestorReverseChart s T.val left width v e (r,y)∈(cert i).domain 0 0) :
    let X := ancestorReverseChart s T.val left width v e
    let g := physicalTwoFlankWeight φ hφ R hR K r₀ r₁
    let q := fun z => actualAncestorReverseWeight j s T.val left width v e z/g (X z).1 (X z).2
    let F := globalOperatorForce (explicitCurvatureTimeGenerator (d.comp (timeReverse T))
      (fun t => hd (timeReverse T t)) b c) W.ageCurvature
    let P := fun r => W.agePath (projIcc 0 T.val T.property r)
    let R₀ := fun r => roughCellPair (fun y => q (r,y)) (F r) (W.ageCurvature r)
    let R₁ := fun r => roughCellPair (fun y => planeY q (r,y)) (F r) (cellVolterra (W.ageCurvature r))
    let R₂ := fun r => roughCellPair (fun y => planeY (planeY q) (r,y)) (F r) (P r)
    let Rₜ := fun r => roughCellPair (fun y => planeT q (r,y)) (P r) (P r)
    let S := fun r => 2*R₀ r+4*R₁ r+2*R₂ r+Rₜ r
    let Z := fun r => W.ageCurvature r
    let time := fun r : ℝ => s+T.val-r
    let X₀ := fun r : ℝ => left+v*(T.val-r)
    let w := fun r : ℝ => width+e*(T.val-r)
    let A₀ := fun r x => deriv (fun ξ => ∑ i,(j i).observe 0 0 ξ (time r)) x+deriv (fun ξ => -(Real.log (g (time r) ξ))/2) x
    let Y := fun r x => Real.exp ((∑ i,(j i).observe 0 0 x (time r))+(-(Real.log (g (time r) x))/2))*
      ((Real.sqrt (w r))⁻¹*jetRep (Z r) ((x-X₀ r)/(w r)))
    let form := fun r => ∫ x, -(deriv (deriv (Y r)) x+(A₀ r x)^2*Y r x)^2+
      (2*(A₀ r x*deriv (Y r) x)+deriv (A₀ r) x*Y r x)^2+(deriv (Y r) x)^2-(A₀ r x*Y r x)^2
    let press := fun r => ∫ x,(physicalFiniteSignedWeakPressure j 0 0 (time r,x)+(deriv (fun τ => g τ x) (time r)+physicalKSHeightSlope φ hφ (time r) x*deriv (g (time r)) x)/(2*g (time r) x))*(Y r x)^2
    ∀ᵐ r ∂volume.restrict (Ioc a h),S r=2*(form r+press r) := by
  intro X g q F P R₀ R₁ R₂ Rₜ S Z time X₀ w A₀ Y form press
  have C := reverse_joint_flank_slice_generator φ hφ s hs l d hd v e M f W b c hbc
  have sub : Ioc a h ⊆ Ioc (0:ℝ) T.val := fun _ hr => ⟨ha.trans_lt hr.1,hr.2.trans ht.le⟩
  have C' := ae_mono (Measure.restrict_mono_set (μ := volume) sub) C
  have Q := reverse_joint_flank_material_window j cert s left width v e R hR hK h₀ h₁ hP l d hl hwidth hd a₀ b₀ c₀ d₀
    ha₀ hab₀ hcd htI hBuf a h ha hah ht A B δ hAa hhB hδ hMap dom
  filter_upwards [C',Q,ae_restrict_mem (μ := (volume:Measure ℝ)) (measurableSet_Ioc (a := a) (b := h))] with r gen mat hr
  let u := projIcc 0 T.val T.property r
  let t := timeReverse T u
  have rt : r∈Icc 0 T.val := mem_Icc_of_Ioc (sub hr)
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
  have eq (y : ℝ) : q (r,y)=Real.exp (2*((∑ i,(j i).observe 0 0 (l t+d t*y) (s+t.val))+(-(Real.log (g (s+t.val) (l t+d t*y)))/2))) := by
    have H := physicalTwoFlankWeight_bounds φ hφ R hR K h₀ h₁ hP (s+t.val) (l t+d t*y)
    have pos : 0<g (s+t.val) (l t+d t*y) := H.1.trans_le H.2.1
    rw [show 2*((∑ i,(j i).observe 0 0 (l t+d t*y) (s+t.val))+(-(Real.log (g (s+t.val) (l t+d t*y)))/2))=
      2*(∑ i,(j i).observe 0 0 (l t+d t*y) (s+t.val))-Real.log (g (s+t.val) (l t+d t*y)) by ring,
      Real.exp_sub,Real.exp_log pos]
    simp only [q,X,actualAncestorReverseWeight,actualAncestorReversePotential,ancestorReverseChart,et,le,wd,time,X₀,w]
  have G := gen n j R hR K hK r₀ r₁ h₀ h₁ hP (fun y => q (r,y)) (fun y => planeT q (r,y))
    (fun x => physicalFiniteSignedWeakPressure j 0 0 (s+t.val,x)+(deriv (fun τ => g τ x) (s+t.val)+physicalKSHeightSlope φ hφ (s+t.val) x*deriv (g (s+t.val)) x)/(2*g (s+t.val) x)) (fun i => htI i _ ti) buf
    (fun y _ => eq y) mat.1 mat.2
  change Rₜ r/2+(R₀ r+2*R₁ r+R₂ r)=_ at G
  change Rₜ r/2+(R₀ r+2*R₁ r+R₂ r)=
    (∫ x, -(deriv (deriv _) x+_^2*_ )^2+(2*(_*deriv _ x)+_*_)^2+(deriv _ x)^2-(_*_)^2)+
      (∫ x,(physicalFiniteSignedWeakPressure j 0 0 (s+t.val,x)+(deriv (fun τ => g τ x) (s+t.val)+physicalKSHeightSlope φ hφ (s+t.val) x*deriv (g (s+t.val)) x)/(2*g (s+t.val) x))*_^2) at G
  have et' := et
  dsimp only [t,u] at et le wd
  simp only [et,et',le,wd] at G
  change Rₜ r/2+(R₀ r+2*R₁ r+R₂ r)=form r+press r at G
  dsimp only [S]
  linarith only [G]
end KS.Stability
