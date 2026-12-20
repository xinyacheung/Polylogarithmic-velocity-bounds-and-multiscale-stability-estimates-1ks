import KS.Stability.Reverse.MaterialPairAssembly
import KS.Stability.Reverse.ActualTimeSlotTop
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem actual_forward_material_flux {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) {p D Z : CellL2}
    (B : C(ℝ,ℝ)) (H : C1ZeroExtension (ancestorExp B p) D Z)
    (t l w v e : ℝ) (ht : 0<t) (hw : 0<w)
    (q qt : ℝ → ℝ) (dq : C(ℝ,ℝ)) (htop : MemLp qt ∞ cellMeasure)
    (hq : EqOn q (fun y => Real.exp (2*B y)) (Ioo 0 1))
    (hd : ∀ y,HasDerivAt (fun z => Real.exp (2*B z)) (dq y) y)
    (mat : ∀ᵐ y ∂cellMeasure,qt y/2-
      (v+e*y-physicalKSHeightSlope φ hφ t (l+w*y))/w*deriv q y/2+
       q y*deriv (physicalKSHeightSlope φ hφ t) (l+w*y)/2=
        q y*physicalFiniteSignedWeakPressure j 0 0 (t,l+w*y)) :
    let U := physicalKSHeightSlope φ hφ t
    let x := fun y : ℝ => l+w*y
    let β := fun y : ℝ => (v+e*y-U (x y))/w
    let d := fun y : ℝ => -β y*dq y/2+deriv U (x y)/2*Real.exp (2*B y)
    roughCellPair qt p p/2+roughCellPair d p p=
      ∫ x,physicalFiniteSignedWeakPressure j 0 0 (t,x)*((Real.sqrt w)⁻¹*jetRep Z ((x-l)/w))^2 := by
  intro U x β d
  have C : ContDiff ℝ 1 U := (physicalKSHeightSlope_space_contDiff_four φ hφ ht).of_le (by norm_num)
  have CX : Continuous x := continuous_const.add (continuous_const.mul continuous_id)
  have Cβ : Continuous β := ((continuous_const.add (continuous_const.mul continuous_id)).sub (C.continuous.comp CX)).div_const _
  have Cd : Continuous d := ((Cβ.neg.mul dq.continuous).div_const _).add
    ((((contDiff_one_iff_deriv.mp C).2.comp CX).div_const _).mul
      (Real.continuous_exp.comp (continuous_const.mul B.continuous)))
  obtain ⟨K,b⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) Cd.continuousOn
  have yr : ∀ᵐ y ∂cellMeasure,y∈Ioo (0:ℝ) 1 := by
    change ∀ᵐ y ∂(volume.restrict (Ioc (0:ℝ) 1)),_
    rw [←restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  apply reverse_material_pair_assembly B p D Z H l w hw qt d _ htop
    (memLp_top_of_bound Cd.aestronglyMeasurable K (yr.mono (fun y h => b y (mem_Icc_of_Ioo h))))
  filter_upwards [mat,yr] with y Hm hy
  have ne : q =ᶠ[𝓝 y] fun x => Real.exp (2*B x) :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hy) (fun _ hx => hq hx)
  rw [ne.deriv_eq,(hd y).deriv,hq hy] at Hm
  dsimp only [d,β,x,U]
  linarith only [Hm]
end KS.Stability
