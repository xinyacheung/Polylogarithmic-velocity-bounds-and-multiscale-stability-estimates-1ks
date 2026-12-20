import KS.Stability.FiniteIntervals.EnvelopeLocalSlope
import KS.Stability.Estimates.EnvelopeTransport
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology
namespace KS.Stability

/-- The buffered finite envelope has the same signed spatial transport
as the full-line gap. Its comparison height is the clipped height of
the original finite slice, so no remote slope bound is used. -/
theorem finiteTwoFoot_wing_transport {H U : ℝ → ℝ} {u v h L K : ℝ}
    (uv : u≤v) (hp : 0<h) (Lp : 0≤L)
    (lip : ∀ x∈Icc u v,∀ y∈Icc u v,|H x-H y|≤L*|x-y|)
    (hU : ∀ x∈Ioo u v,HasDerivAt H (U x) x)
    (UL : ∀ x∈Ioo u v,∀ y∈Ioo u v,|U x-U y|≤K*|x-y|) :
    let C := twoFootEnvelopeIn H h u v
    let Δ := fun x => H x-C x
    let p := deriv C
    ∀ x∈Ioo (u+4*h*L) (v-4*h*L),
      0≤Δ x ∧ HasDerivAt Δ (U x-p x) x ∧ deriv p x*Δ x=-(Δ x/h) := by
  intro C Δ p x hx
  let G := fun y => H (projIcc u v uv y)
  let C₀ := twoFootEnvelope G h
  let J := Ioo (u+4*h*L) (v-4*h*L)
  have length : 0≤4*h*L := by positivity
  have inside (y : ℝ) (hy : y∈J) : y∈Ioo u v :=
    ⟨by linarith only [hy.1,length],by linarith only [hy.2,length]⟩
  have hpG (y : ℝ) (hy : y∈J) : G y=H y := by
    have A := inside y hy
    dsimp only [G]
    rw [projIcc_of_mem uv ⟨A.1.le,A.2.le⟩]
  have lipG := clipped_height_lipschitz uv Lp lip
  have same (y : ℝ) (hy : y∈J) : C y=C₀ y :=
    twoFootEnvelopeIn_eq_clipped_of_buffer hp uv Lp lip ⟨hy.1.le,hy.2.le⟩
  have dx : HasDerivAt Δ (U x-p x) x :=
    (hU x (inside x hx)).fun_sub
      (((finiteTwoFoot_local_slope_lipschitz uv hp Lp lip hU UL).1 x hx).1.hasDerivAt)
  have eqΔ : Δ x=G x-C₀ x := by dsimp only [Δ]; rw [same x hx,hpG x hx]
  have pos : 0≤Δ x := eqΔ.symm ▸ (twoFootEnvelope_gap_bound hp lipG x).1
  refine ⟨pos,dx,?_⟩
  rcases eq_or_lt_of_le pos with zero|deep
  · rw [←zero,zero_div,neg_zero,mul_zero]
  · have gpos : C₀ x<G x := sub_pos.mp (eqΔ ▸ deep)
    obtain ⟨l,r,hl,hr,_,_,_,ha⟩ := twoFootEnvelope_gap_component_feet_of_lipschitz hp lipG gpos
    have form := twoFootEnvelope_eq_on_chord hp lipG hl hr ha
    let q := liftedChordSlope G h l r
    have law : p =ᶠ[𝓝 x] fun y => q-y/h := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2,Ioo_mem_nhds hl hr] with y hy hy'
      have ce : C=ᶠ[𝓝 y] C₀ := (show ∀ᶠ z in 𝓝 y,z∈J from Ioo_mem_nhds hy.1 hy.2).mono (fun z hz => same z hz)
      have eq := (form y ⟨hy'.1.le,hy'.2.le⟩).trans
        (twoFoot_canonical_action_eq (H:=G) (y:=y) hp (hl.trans hr)).symm
      change deriv C y=q-y/h
      rw [ce.deriv_eq]
      exact (twoFootEnvelope_hasDerivAt_of_interior_feet hp lipG hy'.1 hy'.2 eq).deriv
    have Ld : HasDerivAt (fun y : ℝ => q-y/h) (-(1/h)) x := by
      simpa only [id_eq,one_div] using (((hasDerivAt_id x).div_const h).const_sub q)
    rw [(Ld.congr_of_eventuallyEq law).deriv]
    ring

end KS.Stability
