import KS.Stability.Localization.FourthMollification
import KS.Stability.Estimates.ShellTimeCauchy
open Set MeasureTheory Filter
namespace KS.Stability
/-- The spatial average of the squared velocity has a strong L² error.
Only the fourth increment and fourth sum on the same spacetime strip
are used. -/
theorem local_square_velocity_mollification {Z H : Type*} [MeasurableSpace Z] [MeasurableSpace H]
    (μ : Measure Z) [SFinite μ] (π : Measure H) [IsProbabilityMeasure π]
    (u : Z → ℝ) (v : Z → H → ℝ) (I A : ℝ) :
    let m := μ.prod π
    let d := fun p : Z × H => (u p.1-v p.1 p.2)^2
    let s := fun p : Z × H => (u p.1+v p.1 p.2)^2
    let e := fun p : Z × H => ((u p.1)^2-(v p.1 p.2)^2)^2
    MemLp d 2 m → MemLp s 2 m → Integrable e m →
    (∀ᵐ z ∂μ,Integrable (fun h => (v z h)^2) π) →
    (∫ p,(d p)^2 ∂m)≤I → (∫ p,(s p)^2 ∂m)≤A →
    (∫ z,((u z)^2-∫ h,(v z h)^2 ∂π)^2 ∂μ)≤Real.sqrt I*Real.sqrt A := by
  intro m d s e dm sm ei vi di si
  have E := shell_time_cauchy m e d s 1 zero_le_one ei dm sm
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun p => by dsimp only [e,d,s]; rw [abs_of_nonneg (sq_nonneg _)]; exact le_of_eq (by ring))
  have C : (∫ p,e p ∂m)≤Real.sqrt I*Real.sqrt A :=
    (le_abs_self _).trans ((by simpa only [one_mul] using E : |∫ p,e p ∂m|≤_*_).trans
      (mul_le_mul (Real.sqrt_le_sqrt di) (Real.sqrt_le_sqrt si) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have rows := ei.prod_right_ae
  have bound : ∀ᵐ z ∂μ,((u z)^2-∫ h,(v z h)^2 ∂π)^2≤∫ h,e (z,h) ∂π := by
    filter_upwards [vi,rows] with z vz ez
    let f := fun h => (u z)^2-(v z h)^2
    let b := ∫ h,f h ∂π
    have fi : Integrable f π := (integrable_const _).sub vz
    have j := integral_mono ((integrable_const (b^2)).add ((fi.sub (integrable_const b)).const_mul (2*b))) ez
      (fun h => by change b^2+2*b*(f h-b)≤(f h)^2; nlinarith only [sq_nonneg (f h-b)])
    change (∫ h,b^2+2*b*(f h-b) ∂π)≤∫ h,e (z,h) ∂π at j
    have lin : Integrable (fun h => (2*b)*(f h-b)) π := (fi.sub (integrable_const b)).const_mul _
    rw [integral_add (integrable_const (b^2)) lin,integral_const_mul,
      integral_sub (f:=f) (g:=fun _ => b) fi (integrable_const b)] at j
    simp only [integral_const,probReal_univ,one_smul,show (∫ h,f h ∂π)=b from rfl,sub_self,mul_zero,add_zero] at j
    have id : b=(u z)^2-∫ h,(v z h)^2 ∂π := by dsimp only [b,f]; rw [integral_sub (integrable_const _) vz]; simp
    rwa [id] at j
  have q := integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _) ei.integral_prod_left bound
  exact q.trans ((integral_prod e ei).symm.le.trans C)
end KS.Stability