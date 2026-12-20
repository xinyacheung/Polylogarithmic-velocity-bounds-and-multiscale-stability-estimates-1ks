import KS.Stability.Reverse.ActualWeightedZeroJet
import KS.Stability.Reverse.PhysicalCoercivity
import KS.Stability.PhysicalSpace.ActualObservedLayerBoundedFields
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct ENNReal BigOperators
namespace KS.Stability

private theorem fixed_time_top {t : ℝ} {F : ℝ × ℝ → ℝ}
    (h : BoundedMeasurableOnRect ({t} ×ˢ (univ : Set ℝ)) F) :
    MemLp (fun x => F (t,x)) ∞ volume := by
  obtain ⟨f,m,eq,K,_,b⟩ := h
  have inside (x : ℝ) : (t,x)∈({t} : Set ℝ) ×ˢ (univ : Set ℝ) := ⟨rfl,mem_univ _⟩
  have M : Measurable (fun x : ℝ => F (t,x)) := by
    have H : Measurable (fun x : ℝ => f (t,x)) := m.comp (measurable_const.prodMk measurable_id)
    rwa [show (fun x => f (t,x))=(fun x => F (t,x)) from funext (fun x => eq (inside x))] at H
  exact memLp_top_of_bound M.aestronglyMeasurable K (.of_forall fun x => b _ (inside x))

theorem reverse_material_slice_integrable {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (t : ℝ) (i₀ : Fin n)
    (ht : ∀ i,t∈Icc (j i).a (j i).b) (Y : ℝ → ℝ) (hY : MemLp Y 2 volume) :
    let G := fun x => ∑ i,(j i).θ/2*((j i).observedGeometry 0 0 t x)
    let G₀ := fun x => (j i₀).θ/2*((j i₀).observedGeometry 0 0 t x)
    let D := fun x => ∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
    Integrable (fun x => G x*(Y x)^2) ∧ Integrable (fun x => G₀ x*(Y x)^2) ∧
      Integrable (fun x => D x*(Y x)^2) := by
  intro G G₀ D
  let S := ({t}:Set ℝ) ×ˢ (univ:Set ℝ)
  have geo (i) : BoundedMeasurableOnRect S (fun z => (j i).θ/2*((j i).observedGeometry 0 0 z.1 z.2)) :=
    (BoundedMeasurableOnRect.const _).mul ((j i).observedGeometry_bounded 0 0 (fun z hz => by
      have hh : z.1=t := hz.1
      rw [hh]; exact ht i))
  have dd (i) : BoundedMeasurableOnRect S (fun z => (j i).θ*(deriv ((j i).bareObservation 0 0 z.1) z.2)^2) := by
    have d := (j i).observedGapSlope_bounded 0 0 S
    simpa only [sq] using (BoundedMeasurableOnRect.const (S := S) (j i).θ).mul (d.mul d)
  have W := memLp_one_iff_integrable.mpr hY.integrable_sq
  have g : MemLp G ∞ volume := fixed_time_top (BoundedMeasurableOnRect.finset_sum Finset.univ _ (fun i _ => geo i))
  have g₀ : MemLp G₀ ∞ volume := fixed_time_top (geo i₀)
  have d : MemLp D ∞ volume := fixed_time_top (BoundedMeasurableOnRect.finset_sum Finset.univ _ (fun i _ => dd i))
  exact ⟨memLp_one_iff_integrable.mp (g.fun_mul W),memLp_one_iff_integrable.mp (g₀.fun_mul W),
    memLp_one_iff_integrable.mp (d.fun_mul W)⟩
end KS.Stability
