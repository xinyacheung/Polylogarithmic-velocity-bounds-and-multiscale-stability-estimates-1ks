import KS.Stability.FiniteIntervals.HLLockedCap
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- A bad lower comparison produces a single protected spacetime Gibbs
square on the true KS height, with positive mass and an exponential
gap at every nonzero spatial or temporal cutoff derivative. -/
theorem finite_HL_actual_locked_gibbs (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {p epoch x₀ r L a b l h x E A B δ temp : ℝ} (hL : 0<L) (hE : 0≤E)
    (hab : a<b) (hA : 0<A) (hB : 0≤B) (htime : ∀ s∈Icc a b,0<epoch+r^4*(L*s))
    (hx : x∈Ioo (l+2*(b-a)) (h-2*(b-a))) (hδ : 0<δ) (hp : 0<temp)
    (tiny : 3*δ*E≤1) (budget : temp*(8+2*E)*(1+E)≤δ*A^2) :
    let F := finiteProtectedHLSlowHeight φ hφ p epoch x₀ r L
    let U := finiteProtectedHLSlowVelocity φ hφ p epoch x₀ r L
    let e := fun s z => -(L^3)⁻¹*iteratedDeriv 3 (U s) z-(r^2/L)*deriv (U s) z
    (∀ s∈Icc a b,∀ z∈Icc l h, |U s z|≤1 ∧ |e s z|≤E) →
    F b x-finiteProtectedHLValue (F a) l h (b-a) x+4*A*Real.sqrt (b-a)+(A+B)*(b-a)<0 →
    ∃ t∈Ioo a b,∃ y∈Ioo l h,
      let m := U t y
      let D := A/Real.sqrt (t-a)+A/Real.sqrt (b-t)+A+B
      let C := 8+2*E
      let ρ := min (t-a) (b-t)/C
      let w := δ*D*ρ
      let ψ := hLCapTest (F t y) t y (-(m^2/2)-D) m ρ
      let χ := hLCut t y w
      let W := finiteProtectedHLGibbsWeight ψ F χ temp
      D= -e t y ∧ temp≤w ∧ 3*w≤ρ ∧
      Icc (t-3*w) (t+3*w) ⊆ Ioo a b ∧ Icc (y-3*w) (y+3*w) ⊆ Ioo l h ∧
      4*temp^2*Real.exp (-(5+2*E))≤∫ s in (t-3*w)..(t+3*w),∫ z in (y-3*w)..(y+3*w),W s z ∧
      ∀ s∈Icc (t-3*w) (t+3*w),∀ z∈Icc (y-3*w) (y+3*w),
        deriv (fun v => χ v z) s≠0 ∨ deriv (χ s) z≠0 →
        ψ s z-F s z≤ -(δ^2*A^2/(2*C)) := by
  intro F U e cap bad
  obtain ⟨t,ht,y,hy,ed,de,reach,quad⟩ := finite_HL_actual_contact_support φ hφ
    hL zero_le_one hE hab hA hB htime (by simpa only [mul_one] using hx) cap bad
  let m := U t y
  let D := A/Real.sqrt (t-a)+A/Real.sqrt (b-t)+A+B
  let C := 8+2*E
  let ρ := min (t-a) (b-t)/C
  let w := δ*D*ρ
  have locked := finite_HL_locked_cap ht hx (by simpa only [mul_one] using reach) hA hB hδ hp tiny de budget
  obtain ⟨wp,tw,rw₀,T₁,T₂,X₁,X₂,half,drop⟩ := locked
  have tbox : Icc (t-3*w) (t+3*w) ⊆ Ioo a b := fun _ hz => ⟨T₁.trans_le hz.1,hz.2.trans_lt T₂⟩
  have xbox : Icc (y-3*w) (y+3*w) ⊆ Ioo l h := fun _ hz => ⟨X₁.trans_le hz.1,hz.2.trans_lt X₂⟩
  have sc := finite_HL_contact_scale (M:=1) ht hA hB de
  rw [show (4:ℝ)*(1+(1:ℝ)^2)=8 by norm_num,show (2:ℝ)*(1+(1:ℝ)^2)=4 by norm_num] at sc
  obtain ⟨rp,_,_,coeff,_⟩ := sc
  have pρ : temp≤ρ := by linarith only [tw,rw₀,wp]
  refine ⟨t,ht,y,hy,ed,tw,rw₀,tbox,xbox,?_,?_⟩
  · have H := finite_HL_cap_mass_of_jets (q:=-(m^2/2)-D) (m:=m) φ hφ hL zero_le_one hE hp pρ tw
      (show t-3*w≤t-temp by linarith only [tw,wp]) (show t+temp≤t+3*w by linarith only [tw,wp])
      (show y-3*w≤y-temp by linarith only [tw,wp]) (show y+temp≤y+3*w by linarith only [tw,wp])
      (fun s hs => htime s (Ioo_subset_Icc_self (tbox hs)))
      (fun s hs z hz => cap s (Ioo_subset_Icc_self (tbox hs)) z (Ioo_subset_Icc_self (xbox hz)))
    have dp : 0≤D := by dsimp [D]; positivity
    have mb : |m|≤1 := (cap t (Ioo_subset_Icc_self ht) y (Ioo_subset_Icc_self hy)).1
    have msq : m^2≤1 := by nlinarith only [sq_abs m,mul_self_le_mul_self (abs_nonneg _) mb]
    apply le_trans _ H
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    rw [abs_of_nonpos (show -(m^2/2)-D≤0 by linarith only [sq_nonneg m,dp])]
    linarith only [msq,mb,de]
  · intro s hs z hz active
    have H := quad s (tbox hs) z (Ioo_subset_Icc_self (xbox hz)) (half s hs)
    norm_num only [one_pow] at H
    have cost := mul_le_mul_of_nonneg_right coeff (show 0≤(s-t)^2+(z-y)^2 by positivity)
    have S : F t y+(-(m^2/2)-D)*(s-t)+m*(z-y)-((s-t)^2+(z-y)^2)/(2*ρ)≤F s z := by
      change F t y+(-(m^2/2)-D)*(s-t)+m*(z-y)-_≤F s z at H
      norm_num at H
      change (4+A/Real.sqrt (b-t))/(b-t)*_≤(1/(2*ρ))*_ at cost
      have cost₂ : (4+A/Real.sqrt (b-t))/(b-t)*((s-t)^2+(z-y)^2)≤((s-t)^2+(z-y)^2)/(2*ρ) := by simpa only [one_div,div_eq_mul_inv,one_mul,mul_one,mul_comm] using cost
      linarith only [H,cost₂]
    exact (finite_HL_cap_ring_drop rp wp S active).trans (neg_le_neg drop)
end KS.Stability


