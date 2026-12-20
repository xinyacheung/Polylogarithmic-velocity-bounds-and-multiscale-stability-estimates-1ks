import KS.Stability.Clamped.DaviesTrueMass
import KS.Stability.Clamped.DaviesGronwall
import KS.Stability.Clamped.DaviesEnergyNorm

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ENNReal
namespace KS.Stability

/-- Bounded exponential weight propagated from the genuine initial trace.
The amplitude and slope caps refer only to this auxiliary finite window. -/
theorem davies_true_propagation (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (p : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T p P)
    (t : TimeInterval T) (m z Q : ℝ) (hm : 1 ≤ |m|) (hQ₀ : 0 ≤ Q)
    (hM : ∀ r ∈ Icc (s : ℝ) ((s : ℝ)+t), ∀ x, |physicalKSHeightSlope φ hφ r x| ≤ |m|^3)
    (hQ : ∀ r ∈ Icc (s : ℝ) ((s : ℝ)+t), ∀ x, |deriv (physicalKSHeightSlope φ hφ r) x| ≤ Q * |m|^4) :
    let ψ := fun x => (Real.sqrt (daviesWeight m z x) : ℂ)
    let W := weightMul ψ (davies_sqrt_weight m z).1
    ‖W (h1ToL2 (P t))‖ ≤ Real.exp (((53+Q)*m^4/2)*(t : ℝ))*‖W (h1ToL2 p)‖ := by
  intro ψ W
  let L := (53+Q)*m^4
  let ti := fun r : ℝ => projIcc 0 (T : ℝ) T.property (r-s)
  let f := fun r : ℝ => ‖W (h1ToL2 (P (ti r)))‖^2
  let a := (s : ℝ)
  let b := a+(t : ℝ)
  have ha : a ≤ b := le_add_of_nonneg_right t.property.1
  have hf : Continuous f := ((W.continuous.comp (h1ToL2.continuous.comp (P.continuous.comp
    (continuous_projIcc.comp (continuous_id.sub continuous_const))))).norm).pow 2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hti (r : ℝ) (hr : r ∈ Icc a b) : (ti r : ℝ) = r-s := by
    have H : r-s ∈ Icc 0 (T : ℝ) := by
      change (s : ℝ) ≤ r ∧ r ≤ (s : ℝ)+t at hr
      exact ⟨sub_nonneg.mpr hr.1,by linarith only [hr.2,t.property.2]⟩
    exact congrArg Subtype.val (Set.projIcc_of_mem T.property H)
  have he (r : ℝ) : (∫ x, daviesWeight m z x*((h1ToL2 (P (ti r)) x).re)^2) = f r :=
    (davies_energy_norm m z _ (hP.2.1 (ti r))).symm
  have H := davies_gronwall_from_trace f hf ha hL (by
    intro l hl r hr
    have h₁ := hti l ⟨hl.1.le,hl.2⟩
    have h₂ := hti r ⟨hl.1.le.trans hr.1,hr.2⟩
    have e₁ : (s : ℝ)+(ti l : ℝ)=l := by rw [h₁]; ring
    have e₂ : (s : ℝ)+(ti r : ℝ)=r := by rw [h₂]; ring
    have hsub : Icc ((s : ℝ)+(ti l : ℝ)) ((s : ℝ)+(ti r : ℝ)) ⊆ Icc a b := by
      rw [e₁,e₂]; exact Icc_subset_Icc hl.1.le hr.2
    have H := davies_true_mass φ hφ s T hs p P hP (ti l) (ti r)
      (by rw [h₁]; exact sub_pos.mpr hl.1) (by rw [h₁,h₂]; linarith only [hr.1])
      m z Q hm (fun u hu => hM u (hsub hu)) (fun u hu => hQ u (hsub hu))
    dsimp only at H
    rw [e₁,e₂] at H
    change (∫ x, daviesWeight m z x*((h1ToL2 (P (ti r)) x).re)^2) -
      (∫ x, daviesWeight m z x*((h1ToL2 (P (ti l)) x).re)^2) ≤
      L*(∫ y in l..r, ∫ x, daviesWeight m z x*((h1ToL2 (P (ti y)) x).re)^2) at H
    simpa only [he] using H)
  have hb₀ : ti b = t := Subtype.ext (by rw [hti b ⟨ha,le_rfl⟩]; dsimp [a,b]; ring)
  have ha₀ : ti a = initialTime T := Subtype.ext (by rw [hti a ⟨le_rfl,ha⟩]; exact sub_self _)
  have hd : b-a = (t : ℝ) := by dsimp [a,b]; ring
  dsimp only [f] at H
  rw [hb₀,ha₀,hP.1,hd] at H
  have hex : Real.exp (L*(t : ℝ)) = Real.exp ((L/2)*(t : ℝ))^2 := by
    rw [sq,← Real.exp_add]; congr 1; ring
  rw [hex] at H
  change _ ≤ Real.exp ((L/2)*(t : ℝ))*‖W (h1ToL2 p)‖
  nlinarith only [H,norm_nonneg (W (h1ToL2 (P t))),mul_nonneg (Real.exp_pos ((L/2)*(t : ℝ))).le (norm_nonneg (W (h1ToL2 p)))]

end KS.Stability