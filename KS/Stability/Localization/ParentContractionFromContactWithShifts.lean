import KS.Stability.Localization.ActualLimitLowerContactWithShifts
import KS.Stability.Localization.RealCollarHalfShifts
import KS.Stability.Localization.ParentCollarToQuadraticContact
import KS.Stability.Localization.ParentCollarFailureTail
import KS.Stability.Estimates.TerminalParentMassJacobian
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace KS.Stability
set_option maxHeartbeats 1600000
/-- Uniform true parent contraction follows from the quadratic lower test
on joint limits of real solutions. The collar multiplier and receiver
factor are fixed before the prescribed contraction or any background. -/
theorem local_parent_contraction_from_quadratic_contact_with_shifts (contacts : KSActualLimitLowerContactWithShifts) :
    ∃ C c : ℝ,1≤C ∧ 0<c ∧ c≤1 ∧ ∀ d : ℝ,0<d → d<1 →
    ∃ F η : ℝ,1≤F ∧ 0<η ∧ KSLocalParentContraction C d (c*d^5) F η := by
  obtain ⟨C₀,M,c,c₀,m1,cp,c32,rule⟩ := local_parent_collar_to_quadratic_contact
  obtain ⟨Cs,Ms,cs,ms,shifts⟩ := local_real_collar_half_shifts
  let C := max C₀ Cs
  have C0 : C₀≤C := le_max_left .. 
  have CS : Cs≤C := le_max_right ..
  refine ⟨C,c,c₀.trans C0,cp,by linarith,?_⟩
  intro d dp d1
  let l := c*d^5
  have H : ∃ F η : ℝ,1≤F ∧ 0<η ∧ ∀ z : LocalParentSample,
      z.Protect C → F≤z.radius → z.antidiffusion≤η → z.terminalMass l≤d^5 := by
    by_contra! h
    have B (n : ℕ) := h ((n:ℝ)+1) (1/((n:ℝ)+1))
      (by linarith only [Nat.cast_nonneg (α:=ℝ) n] : 1≤(n:ℝ)+1) (by positivity)
    choose z hz using B
    obtain ⟨tail,ts,big,anti,grow,ratio⟩ := local_parent_collar_failure_tail
      (fun n => (z n).radius) (fun n => (z n).ρ) (fun n => by linarith only [(hz n).2.1]) (fun n => (hz n).2.2.1)
    let q := fun n => z (tail n)
    have P (n : ℕ) := (hz (tail n)).1
    let r := fun n => (q n).ρ*(q n).radius^(1/6:ℝ)
    let L := fun n => (q n).radius^(5/6:ℝ)
    let σ := fun n => (q n).radius^(-(5/4):ℝ)
    have bp (n : ℕ) : 0<(q n).radius := (Real.exp_pos 1).trans_le (big n)
    obtain ⟨lp,sp,sq,sn,van,_⟩ := local_parent_failure_coefficients (fun n => (q n).radius) (fun n => (q n).ρ) bp grow ratio
    have access (D : ℝ) (DC : D≤C) (n : ℕ) : (q n).Protect D := by
      have actual : (q n).Protect C := P n
      obtain ⟨rp,a1,past,balls,jets⟩ := actual
      refine ⟨rp,a1,past,?_,?_⟩
      all_goals
        intro t ht y hy
        have log := Real.log_nonneg (by linarith only [a1,bp n] : 1≤2+(q n).oldJetCap+(q n).radius)
        have width := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right DC (bp n).le)
          (by linarith : 0≤1+Real.log (2+(q n).oldJetCap+(q n).radius))
        have member := Icc_subset_Icc (neg_le_neg width) width hy
      · exact balls t ht y member
      · exact jets t ht y member
    have old := access C₀ C0
    have sh := access Cs CS
    have shifted := shifts (fun n => (q n).φ) (fun n => (q n).realφ) (fun n => (q n).p) (fun n => (q n).epoch) (fun n => (q n).center)
      (fun n => (q n).ρ) (fun n => (q n).radius) (fun n => (q n).oldJetCap) (-1) 0 (by norm_num) (by norm_num) big (fun n => (sh n).2.1) anti
      (by simpa only [mul_neg_one,mul_zero] using fun n => (sh n).2.2.1)
      (by intro n t ht y hy; exact (sh n).2.2.2.1 t (by simpa only [mul_neg_one,mul_zero] using ht) y (abs_le.mp hy))
      (by intro n t ht y hy; have J := (sh n).2.2.2.2 t (by simpa only [mul_neg_one,mul_zero] using ht) y (abs_le.mp hy)
          simpa only [LocalParentSample.velocity,iteratedDeriv_succ,iteratedDeriv_zero] using J)
    obtain ⟨F,w,sub,sm,hc,conv,pos,mass,bending,arrive⟩ := rule d dp d1 (fun n => (q n).φ) (fun n => (q n).realφ)
      (fun n => (q n).p) (fun n => (q n).epoch) (fun n => (q n).center) (fun n => (q n).ρ)
      (fun n => (q n).radius) (fun n => (q n).oldJetCap)
      big (fun n => (old n).2.1) anti grow ratio (fun n => (old n).2.2.1)
      (fun n t ht x hx => (old n).2.2.2.1 t ht x (abs_le.mp hx))
      (fun n t ht x hx => (old n).2.2.2.2 t ht x (abs_le.mp hx))
    have cont := contacts (fun n => (q (sub n)).φ) (fun n => (q (sub n)).realφ)
      (fun n => (q (sub n)).p) (fun n => (q (sub n)).epoch) (fun n => (q (sub n)).center)
      (r ∘ sub) (L ∘ sub) (σ ∘ sub) (1+M) (by linarith)
      (fun n => lp _) (fun n => sp _) (fun n => sq _) (sn.comp sm.tendsto_atTop) (van.comp sm.tendsto_atTop)
      pos mass bending ⟨Ms,zero_le_one.trans ms,fun n => shifted (sub n)⟩ F w hc conv
    obtain ⟨n,hn⟩ := (arrive cont).exists
    have J := actual_terminal_parent_mass_jacobian C l (q (sub n)) (P _) (bp _)
    have paid : (q (sub n)).terminalMass l≤d^5 := by rw [←J]; exact hn
    exact (not_le_of_gt (hz (tail (sub n))).2.2.2) paid
  obtain ⟨F,η,hF,hη,terminal⟩ := H
  refine ⟨F,η,hF,hη,?_⟩
  intro φ hφ p s X ρ B A rp bF a1 anti T W U past mass jets
  let z : LocalParentSample := ⟨φ,hφ,p,s,X,ρ,B,A⟩
  exact terminal z ⟨rp,a1,past,mass,jets⟩ bF anti
end KS.Stability
