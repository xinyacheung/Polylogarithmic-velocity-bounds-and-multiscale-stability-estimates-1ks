import KS.Stability.FiniteIntervals.GeometrySameFeet
import KS.Stability.FiniteIntervals.EnvelopeLocalSlope
import KS.Stability.PhysicalSpace.ActualFiniteFootError
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology
namespace KS.Stability

/-- The receiving wing uses the actual measurable finite chord ends.
Their spacing is precisely the age times their true velocity drop,
including the contact case. A small wing platform therefore pays the
geometric source by its own squared amplitude. -/
theorem PhysicalFiniteHeightLayer.wing_actual_foot_span {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) {t x : ℝ} (ap : 0<j.a)
    (ht : t∈Icc j.a j.b) (Lp : 0<j.L)
    (buffer : ∀ y,|y-x|≤4*j.age*(j.L:ℝ) →
      y∈Icc (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ))) :
    let H := physicalKSGalileanHeight φ hφ j.speed j.epoch
    let U := physicalKSGalileanVelocity φ hφ j.speed j.epoch
    let f := finiteClippedEnvelopeGap H j.hab j.huv j.age
    let l := x-gapRayLength f (-1) (t,x)
    let r := x+gapRayLength f 1 (t,x)
    0≤r-l ∧ r-l=j.age*(U t l-U t r) ∧ f (t,l)=0 ∧ f (t,r)=0 := by
  intro H U f l r
  let G := fun y => H t (projIcc j.u j.v j.huv y)
  let C := twoFootEnvelope G j.age
  have lip := clipped_height_lipschitz j.huv j.L.coe_nonneg (j.spaceLip t ht)
  have w : 0≤4*j.age*(j.L:ℝ) := by have H := j.hAge; positivity
  have hx : x∈Icc (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)) :=
    buffer x (by simpa only [sub_self,abs_zero] using w)
  have matchC (y : ℝ) (hy : y∈Icc (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ))) :
      twoFootEnvelopeIn (H t) j.age j.u j.v y=C y :=
    twoFootEnvelopeIn_eq_clipped_of_buffer j.hAge j.huv j.L.coe_nonneg (j.spaceLip t ht) hy
  have matchH (y : ℝ) (hy : y∈Icc (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ))) : H t y=G y := by
    change H t y=H t (projIcc j.u j.v j.huv y)
    rw [projIcc_of_mem j.huv ⟨by linarith only [hy.1,w],by linarith only [hy.2,w]⟩]
  have sub : C x≤G x := sub_nonneg.mp (twoFootEnvelope_gap_bound j.hAge lip x).1
  rcases lt_or_eq_of_le sub with deep|zero
  · obtain ⟨l₀,r₀,hl₀,hr₀,C₁,C₂,inside,att⟩ :=
      twoFootEnvelope_gap_component_feet_of_lipschitz j.hAge lip deep
    have length := twoFootEnvelope_strict_chord_span j.hAge lip hl₀ hr₀ deep att
    have put (y : ℝ) (hy : y∈Icc l₀ r₀) :
        y∈Icc (j.u+4*j.age*(j.L:ℝ)) (j.v-4*j.age*(j.L:ℝ)) :=
      buffer y (abs_le.mpr ⟨by linarith only [hl₀,hr₀,length,hy.1],by linarith only [hl₀,hr₀,length,hy.2]⟩)
    have h₁ := put l₀ ⟨le_rfl,hl₀.le.trans hr₀.le⟩
    have h₂ := put r₀ ⟨hl₀.le.trans hr₀.le,le_rfl⟩
    have inner (y : ℝ) (hy : y∈Ioo l₀ r₀) : twoFootEnvelopeIn (H t) j.age j.u j.v y<H t y := by
      have hy' := put y (Ioo_subset_Icc_self hy)
      rw [matchC y hy',matchH y hy']
      exact inside y hy
    have Eq := finiteClippedEnvelopeRays_eq_actual_feet j.hab j.huv j.hAge Lp
      ht buffer (j.spaceLip t ht) hl₀ hr₀
      (by change twoFootEnvelopeIn (H t) j.age j.u j.v l₀=H t l₀; rw [matchC l₀ h₁,matchH l₀ h₁]; exact C₁)
      (by change twoFootEnvelopeIn (H t) j.age j.u j.v r₀=H t r₀; rw [matchC r₀ h₂,matchH r₀ h₂]; exact C₂) inner
    have left : l=l₀ := by change x-gapRayLength f (-1) (t,x)=l₀; rw [Eq.1]; ring
    have right : r=r₀ := by change x+gapRayLength f 1 (t,x)=r₀; rw [Eq.2]; ring
    have pos : 0<4*j.age*(j.L:ℝ) := by have H := j.hAge; exact mul_pos (mul_pos (by norm_num) H) Lp
    have derivG (y : ℝ) (hy : y∈Ioo j.u j.v) : HasDerivAt G (U t y) y := by
      apply (hasDerivAt_physicalKSGalileanHeight_space φ hφ j.speed j.epoch t y (ap.trans_le ht.1)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      change H t (projIcc j.u j.v j.huv z)=H t z
      rw [projIcc_of_mem j.huv (Ioo_subset_Icc_self hz)]
    obtain ⟨L,R⟩ := twoFootEnvelope_foot_tangents j.hAge lip hl₀ hr₀ att
      (derivG l₀ ⟨by linarith only [h₁.1,pos],by linarith only [h₁.2,pos]⟩)
      (derivG r₀ ⟨by linarith only [h₂.1,pos],by linarith only [h₂.2,pos]⟩)
    rw [left,right]
    refine ⟨sub_nonneg.mpr (hl₀.le.trans hr₀.le),?_,?_,?_⟩
    · have E : U t l₀+l₀/j.age=U t r₀+r₀/j.age := L.trans R.symm
      field_simp [j.hAge.ne'] at E
      linarith only [E]
    · change finiteClippedEnvelopeGap H j.hab j.huv j.age (t,l₀)=0
      rw [finiteClippedEnvelopeGap_eq_buffer j.hab j.huv j.hAge j.L.coe_nonneg ht h₁ (j.spaceLip t ht)]
      change H t l₀-twoFootEnvelopeIn (H t) j.age j.u j.v l₀=0
      rw [matchC l₀ h₁,matchH l₀ h₁]
      exact sub_eq_zero.mpr C₁.symm
    · change finiteClippedEnvelopeGap H j.hab j.huv j.age (t,r₀)=0
      rw [finiteClippedEnvelopeGap_eq_buffer j.hab j.huv j.hAge j.L.coe_nonneg ht h₂ (j.spaceLip t ht)]
      change H t r₀-twoFootEnvelopeIn (H t) j.age j.u j.v r₀=0
      rw [matchC r₀ h₂,matchH r₀ h₂]
      exact sub_eq_zero.mpr C₂.symm
  · have eq : f (t,x)=0 := by
      change finiteClippedEnvelopeGap H j.hab j.huv j.age (t,x)=0
      rw [finiteClippedEnvelopeGap_eq_buffer j.hab j.huv j.hAge j.L.coe_nonneg ht hx (j.spaceLip t ht)]
      change H t x-twoFootEnvelopeIn (H t) j.age j.u j.v x=0
      rw [matchC x hx,matchH x hx,zero,sub_self]
    have close := (finiteClippedEnvelopeGap_contact_zero j.hab j.huv j.hAge j.L.coe_nonneg j.spaceLip eq).2.2
    have L : l=x := by dsimp only [l]; rw [close (-1),sub_zero]
    have R : r=x := by dsimp only [r]; rw [close 1,add_zero]
    rw [L,R]
    exact ⟨by simp,by simp,eq,eq⟩

end KS.Stability
