import KS.Stability.FiniteIntervals.HLActualCapCut
import KS.Stability.FiniteIntervals.HLRingError
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
noncomputable def hLCapTest (f t y q m r s z : ℝ) :=
  f+q*(s-t)+m*(z-y)-((s-t)^2+(z-y)^2)/r

theorem finite_HL_cap_mass (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p epoch x₀ r L a b l h t y q m ρ w temp M E : ℝ}
    (hL : 0<L) (hM : 0≤M) (hE : 0≤E) (hp : 0<temp) (wr : temp≤ρ) (ww : temp≤w)
    (hta : a≤t-temp) (htb : t+temp≤b) (hyl : l≤y-temp) (hyh : y+temp≤h)
    (htime : ∀ s∈Icc a b,0<epoch+r^4*(L*s)) :
    let F := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let ψ := hLCapTest (F t y) t y q m ρ
    let χ := hLCut t y w
    let W := finiteProtectedHLGibbsWeight ψ F χ temp
    (∀ τ∈Icc a b,∀ z∈Icc l h, |U τ z|≤M ∧
        |-(L^3)⁻¹*iteratedDeriv 3 (U τ) z-(r^2/L)*deriv (U τ) z|≤E) →
    ContinuousOn (Function.uncurry W) (Icc a b ×ˢ Icc l h) →
    4*temp^2*Real.exp (-(|q|+|m|+2+M^2/2+E+M)) ≤ ∫ s in a..b,∫ z in l..h,W s z := by
  intro F U ψ χ W cap cw
  have K := finite_HL_height_modulus φ hφ hL hM hE htime cap
  apply finite_HL_gibbs_mass φ hφ p epoch x₀ r L temp _ a b l h t y hp ψ χ hta htb hyl hyh cw
    (fun _ _ _ _ => mul_nonneg hLUnitBump.nonneg hLUnitBump.nonneg)
  intro s hs z hz
  have dt : |s-t|≤temp := abs_le.mpr ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
  have dz : |z-y|≤temp := abs_le.mpr ⟨by linarith only [hz.1],by linarith only [hz.2]⟩
  refine ⟨HL_cut_core (hp.trans_le ww) (dt.trans ww) (dz.trans ww),?_⟩
  have H := K t ⟨by linarith only [hta,hp],by linarith only [htb,hp]⟩ s ⟨hta.trans hs.1,hs.2.trans htb⟩
    y ⟨by linarith only [hyl,hp],by linarith only [hyh,hp]⟩ z ⟨hyl.trans hz.1,hz.2.trans hyh⟩
  have qt := (abs_le.mp (show |q*(s-t)|≤|q| * temp by rw [abs_mul]; exact mul_le_mul_of_nonneg_left dt (abs_nonneg _))).1
  have mx := (abs_le.mp (show |m*(z-y)|≤|m| * temp by rw [abs_mul]; exact mul_le_mul_of_nonneg_left dz (abs_nonneg _))).1
  have quad : ((s-t)^2+(z-y)^2)/ρ≤2*temp := by
    apply (div_le_iff₀ (hp.trans_le wr)).mpr
    nlinarith only [sq_abs (s-t),sq_abs (z-y),mul_self_le_mul_self (abs_nonneg _) dt,
      mul_self_le_mul_self (abs_nonneg _) dz,mul_le_mul_of_nonneg_left wr hp.le]
  change _ ≤ F t y+q*(s-t)+m*(z-y)-_ -F s z
  linarith only [(abs_le.mp H).2,mul_le_mul_of_nonneg_left dt (show 0≤M^2/2+E by positivity),
    mul_le_mul_of_nonneg_left dz hM,qt,mx,quad]
end KS.Stability

