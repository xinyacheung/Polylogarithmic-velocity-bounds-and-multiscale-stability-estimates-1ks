import KS.Stability.Reverse.JointFlankPressure
import KS.Stability.Reverse.JointFlankTest
import KS.Stability.Reverse.ActualTimeSlotTop
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem reverse_joint_flank_material_window
    {n : ℕ} {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (cert : ∀ i,ObservedAncestorProtection (j i)) (s left width v e : ℝ)
    (R : ℝ) (hR : 0<R) {K : ℝ} (hK : 0<K) {r₀ r₁ : ℝ}
    (h₀ : 0≤r₀) (h₁ : r₀<r₁) (hP : 0<1-3*r₁^4/20)
    (l d : C(TimeInterval T,ℝ)) (hl : ∀ t,l t=left+v*t.val) (hw : ∀ t,d t=width+e*t.val) (hd : ∀ t,0<d t)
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
    ∀ᵐ r ∂volume.restrict (Ioc a h),
      let u := projIcc 0 T.val T.property r
      let f := timeReverse T u
      let t := s+f.val
      let x := fun y : ℝ => l f+d f*y
      let U := physicalKSHeightSlope φ hφ t
      let β := fun y : ℝ => (v+e*y-U (x y))/d f
      MemLp (fun y => planeT q (r,y)) ∞ cellMeasure ∧
      ∀ᵐ y ∂cellMeasure,planeT q (r,y)/2+β y*deriv (fun z => q (r,z)) y/2+
        q (r,y)*deriv U (x y)/2=q (r,y)*(physicalFiniteSignedWeakPressure j 0 0 (t,x y)+(deriv (fun τ => g τ (x y)) t+U (x y)*deriv (g t) (x y))/(2*g t (x y))) := by
  intro X g q
  have E := reverse_joint_flank_pressure j cert R hR hK h₀ h₁ hP s T.val left width v e a₀ b₀ c₀ d₀ ha₀ hab₀ htI hBuf
  obtain ⟨N,⟨J⟩⟩ := reverse_joint_flank_test j R hR hK h₀ h₁ hP s T.val left width v e
    a₀ b₀ c₀ d₀ ha₀ hab₀ hcd htI hBuf hAa hah hhB hδ hMap
  have Q : ∀ᵐ r ∂volume.restrict (Ioc a h),MemLp (fun y => planeT q (r,y)) ∞ cellMeasure :=
    reverse_smooth_limit_top (fun n r => J.w n r 0) _ N J.timeBound J.timeLimit
  filter_upwards [ae_restrict_of_ae (s := Ioc a h) E,Q,ae_restrict_mem (μ := (volume:Measure ℝ)) (measurableSet_Ioc (a := a) (b := h))] with r re qt hr
  intro u f t x U β
  have rt : r∈Icc 0 T.val := ⟨le_trans ha hr.1.le,le_trans hr.2 ht.le⟩
  have tm : f.val=T.val-r := by
    change T.val-(projIcc 0 T.val T.property r).val=T.val-r
    rw [congrArg Subtype.val (projIcc_of_mem T.property rt)]
  have wd : d f=width+e*(T.val-r) := (hw f).trans (by rw [tm])
  have le : l f=left+v*(T.val-r) := (hl f).trans (by rw [tm])
  have ge (y : ℝ) : ancestorReverseChart s T.val left width v e (r,y)=(t,x y) := by
    unfold ancestorReverseChart
    dsimp only [t,x]
    rw [wd,le,tm]
    congr 1; ring
  refine ⟨qt,?_⟩
  change ∀ᵐ y ∂(volume.restrict (Ioc (0:ℝ) 1)),_
  rw [←restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_of_ae (s := Ioo (0:ℝ) 1) (re (wd ▸ (hd f).ne')),ae_restrict_mem measurableSet_Ioo] with y H hy
  have cover := hMap (x := (r,y)) ⟨⟨(hAa.trans hr.1).le,hr.2.trans hhB.le⟩,⟨by linarith [hy.1],by linarith [hy.2]⟩⟩
  have eq := H cover (dom r hr y hy)
  change planeT q (r,y)/2+_+_=q (r,y)*(physicalFiniteSignedWeakPressure j 0 0 _+_) at eq
  rw [ge y,←wd] at eq
  have qe : actualAncestorReverseWeight j s T.val left width v e (r,y)/g t (x y)=q (r,y) := by
    change _=actualAncestorReverseWeight j s T.val left width v e (r,y)/g (ancestorReverseChart s T.val left width v e (r,y)).1 (ancestorReverseChart s T.val left width v e (r,y)).2
    rw [ge y]
  change planeT q (r,y)/2+β y*deriv (fun z => q (r,z)) y/2+(actualAncestorReverseWeight j s T.val left width v e (r,y)/g t (x y))*deriv U (x y)/2=_ at eq
  rw [qe] at eq
  exact eq
end KS.Stability
