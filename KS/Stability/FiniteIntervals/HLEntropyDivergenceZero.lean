import KS.Stability.FiniteIntervals.HLActualCapCurrents
import KS.Stability.FiniteIntervals.ProtectedHLActualEntropyConsumer
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Centered entropy conservation fluxes vanish on a genuine rectangular
cap. None of the three densities requires differentiating the stress in time. -/
theorem finite_HL_entropy_divergence_zero {a b l h m V temp : ℝ} (ab : a≤b) (lh : l≤h)
    (w u J : ℝ → ℝ → ℝ)
    (wt : ∀ t∈Icc a b,∀ z∈Icc l h,DifferentiableAt ℝ (fun s => w s z) t)
    (wx : ∀ t∈Icc a b,∀ z∈Icc l h,DifferentiableAt ℝ (w t) z)
    (ut : ∀ t∈Icc a b,∀ z∈Icc l h,DifferentiableAt ℝ (fun s => u s z) t)
    (ux : ∀ t∈Icc a b,∀ z∈Icc l h,DifferentiableAt ℝ (u t) z)
    (jx : ∀ t∈Icc a b,∀ z∈Icc l h,DifferentiableAt ℝ (J t) z)
    (bt : ∀ z∈Icc l h,w a z=0 ∧ w b z=0) (bx : ∀ t∈Icc a b,w t l=0 ∧ w t h=0) :
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))
    let FT := fun t z => deriv (fun s => w s z*((u s z-m)^2/2)) t
    let FX := fun t z => deriv (fun y => w t y*(finiteProtectedHLEntropyFlux (u t y) m-J t y)) z
    let WT := fun t z => deriv (fun s => w s z) t
    let WX := fun t z => deriv (w t) z
    (∀ g∈[FT,FX,WT,WX],ContinuousOn (Function.uncurry g) (Icc a b ×ˢ Icc l h)) →
    (∫ z,temp*(FT z.1 z.2+FX z.1 z.2)-(temp*V/2)*(WT z.1 z.2+m*WX z.1 z.2) ∂μ)=0 := by
  intro μ FT FX WT WX cont
  have T := finite_HL_rectangle_integrals ab lh FT (cont _ (by simp))
  have X := finite_HL_rectangle_integrals ab lh FX (cont _ (by simp))
  have W := finite_HL_rectangle_integrals ab lh WT (cont _ (by simp))
  have Y := finite_HL_rectangle_integrals ab lh WX (cont _ (by simp))
  have Z₁ := finiteProtectedHL_zero_boundary_flux ab lh
    (fun s z => w s z*((u s z-m)^2/2)) (fun s z => w s z*(finiteProtectedHLEntropyFlux (u s z) m-J s z))
    FT FX T.1 T.2.1 X.2.2.1
    (by intro z hz t ht; apply DifferentiableAt.hasDerivAt; exact (wt t ht z hz).mul ((((ut t ht z hz).sub_const m).pow 2).div_const 2))
    (by intro t ht z hz; apply DifferentiableAt.hasDerivAt; have W₀ := wx t ht z hz; have U₀ := ux t ht z hz; have J₀ := jx t ht z hz; dsimp [finiteProtectedHLEntropyFlux]; fun_prop)
    (by intro z hz; rw [(bt z hz).1,(bt z hz).2,zero_mul,zero_mul])
    (by intro t ht; rw [(bx t ht).1,(bx t ht).2,zero_mul,zero_mul])
  have Z₂ := finiteProtectedHL_zero_boundary_flux ab lh w w WT WX W.1 W.2.1 Y.2.2.1
    (fun z hz t ht => (wt t ht z hz).hasDerivAt) (fun t ht z hz => (wx t ht z hz).hasDerivAt)
    (fun z hz => (bt z hz).2.trans (bt z hz).1.symm) (fun t ht => (bx t ht).2.trans (bx t ht).1.symm)
  have f₁ := integral_sub ((T.1.add X.1).const_mul temp) ((W.1.add (Y.1.const_mul m)).const_mul (temp*V/2))
  have f₂ := integral_add T.1 X.1
  have f₃ := integral_add W.1 (Y.1.const_mul m)
  simp only [Pi.add_apply,Function.uncurry] at f₁ f₂ f₃
  rw [f₁,integral_const_mul,integral_const_mul,f₂,f₃,integral_const_mul,
    T.2.2.2,X.2.2.2,W.2.2.2,Y.2.2.2,Z₁.1,Z₁.2,Z₂.1,Z₂.2]
  ring
end KS.Stability

