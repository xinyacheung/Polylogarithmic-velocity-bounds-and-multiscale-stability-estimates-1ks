import KS.Stability.Clamped.ReverseAncestorChartCalculus
import KS.Stability.Reverse.JointFlankSpatialFamily
import KS.Stability.PhysicalSpace.FlankActualCoefficients
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

set_option maxHeartbeats 1500000
/-- Differentiate the actual smooth two-flank weight on a moving reflected
wall using its continuous *time* partial and the classical spatial section. -/
theorem reverse_joint_flank_chart (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (R : ℝ) (hR : 0<R) {K : ℝ} (hK : 0<K) (r₀ r₁ : ℝ)
    (s T l w v e r y a b c d : ℝ) (ha : 0<a)
    (hz : ancestorReverseChart s T l w v e (r,y)∈Ioo a b ×ˢ Ioo c d) :
    let X := ancestorReverseChart s T l w v e
    let W := physicalTwoFlankWeight φ hφ R hR K r₀ r₁
    let t := (X (r,y)).1
    let x := (X (r,y)).2
    let wt := deriv (fun τ => W τ x) t
    let wx := deriv (W t) x
    HasDerivAt (fun ρ => W (X (ρ,y)).1 (X (ρ,y)).2) (-wt-(v+e*y)*wx) r ∧
      HasDerivAt (fun η => W (X (r,η)).1 (X (r,η)).2) ((w+e*(T-r))*wx) y := by
  intro X W t x wt wx
  let J := reverse_joint_flank_weight_jet φ hφ R hR hK r₀ r₁ ha
    (hz.1.1.trans hz.1.2).le (hz.2.1.trans hz.2.2).le
  have dx (t : ℝ) (ht : t∈Ioo a b) (x : ℝ) (hx : x∈Ioo c d) :
      HasDerivAt (W t) (J.dx t x) x := J.d (t,x) ⟨mem_Icc_of_Ioo ht,mem_Icc_of_Ioo hx⟩
  have jc := J.cx.mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have dt := (physicalTwoFlankWeight_time_differentiable_actual φ hφ R hR hK r₀ r₁ (ha.trans hz.1.1) x).hasDerivAt
  have tr := reverse_affine_chain_at W J.dx s T l w v e r y a b c d wt hz dt dx
    (jc.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz))
  have eqx : wx=J.dx t x := (dx t hz.1 x hz.2).deriv
  rw [eqx]
  refine ⟨tr,?_⟩
  have hy : HasDerivAt (fun η => (X (r,η)).2) (w+e*(T-r)) y := by
    simpa only [X,ancestorReverseChart,id_eq,mul_one] using
      (((hasDerivAt_id y).const_mul (w+e*(T-r))).const_add (l+v*(T-r)))
  rw [mul_comm]
  have HH := (dx t hz.1 x hz.2).comp y hy
  exact HH
end KS.Stability