import KS.Stability.Reverse.JointStepPhaseReplacement
import KS.Stability.DeepWings.ActualWingSampleVarianceTransfer

open Set Filter MeasureTheory SchwartzMap
open scoped ContDiff
namespace KS.Stability

/-- At the centered competitor, the true relative square is paid by
the core length, two actual wing variances, the amplitude clipping
error, and the same normalized profile's L¹ step error. -/
theorem actual_deep_wing_centered_square (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) {t z c Z M a k m E : ℝ} (tp : 0<t)
    (cp : 0≤c) (zp : 0≤Z) (mp : 0≤M) (ap : 0≤a) (kp : 0<k)
    (Φ χ ζL ζR : ℝ→ℝ) (sL sR : ℝ)
    (cf : Continuous Φ) (cw : Continuous χ) (ck : HasCompactSupport χ)
    (lc : Continuous ζL) (rc : Continuous ζR)
    (lk : HasCompactSupport ζL) (rk : HasCompactSupport ζR)
    (range : ∀ x,χ x∈Icc (0:ℝ) 1) (ζp : ∀ x,0≤ζL x ∧ 0≤ζR x)
    (wave : ∀ y,|Φ y|≤Z)
    (dint : Integrable (fun y=> |Φ y-(if y≤0 then 1 else -1)|))
    (lr : |m+a-sL|≤E ∧ |m-a-sR|≤E)
    (wings : ∀ x,χ x≠0 → c< |x-z| →
      (x≤z → 1≤ζL x) ∧ (z<x → 1≤ζR x)) :
    let U := physicalKSHeightSlope φ hφ t
    (∀ x,χ x≠0 → |U x-m|≤M) →
    (∫ x,χ x*(U x-m-a*Φ (k*(x-z)))^2)≤
      2*c*(M+a)^2+2*((∫ x,ζL x*(U x-sL)^2)+(∫ x,ζR x*(U x-sR)^2))+
        2*E^2*(∫ x,ζL x+ζR x)+
        a*(2*M+a*(Z+1))*k⁻¹*(∫ y,|Φ y-(if y≤0 then 1 else -1)|) := by
  intro U cap
  have UC : Continuous U := (physicalKSHeightSlope_space_contDiff_four φ hφ tp).continuous
  have repl := reverse_joint_step_phase_replacement U Φ χ UC cf cw ck range mp zp ap kp cap wave dint z
  let I := Icc (z-c) (z+c)
  let A := fun x => χ x*(U x-(if x≤z then m+a else m-a))^2
  let L := fun x => ζL x*(U x-sL)^2
  let R := fun x => ζR x*(U x-sR)^2
  let G := fun x => ζL x+ζR x
  let F := I.indicator (fun _=>(M+a)^2)
  have fI : Integrable F := (integrable_indicator_iff measurableSet_Icc).2
    ((continuous_const : Continuous (fun _ : ℝ=>(M+a)^2)).integrableOn_Icc)
  have lI : Integrable L := (lc.mul ((UC.sub continuous_const).pow 2)).integrable_of_hasCompactSupport lk.mul_right
  have rI : Integrable R := (rc.mul ((UC.sub continuous_const).pow 2)).integrable_of_hasCompactSupport rk.mul_right
  have gI : Integrable G := (lc.integrable_of_hasCompactSupport lk).add (rc.integrable_of_hasCompactSupport rk)
  have A₁ (u : ℝ) : Integrable (fun x=>χ x*(U x-u)^2) :=
    (cw.mul ((UC.sub continuous_const).pow 2)).integrable_of_hasCompactSupport ck.mul_right
  have main : Integrable A := by
    refine (Integrable.piecewise (measurableSet_Iic (a:=z)).nullMeasurableSet
      (A₁ (m+a)).integrableOn (A₁ (m-a)).integrableOn).congr (Eventually.of_forall (fun x=>?_))
    by_cases h : x≤z <;> simp [A,h,Set.piecewise]
  have point (x : ℝ) : A x≤F x+2*(L x+R x)+2*E^2*G x := by
    obtain ⟨hl,hr⟩ := ζp x
    have l0 : 0≤L x := mul_nonneg hl (sq_nonneg _)
    have r0 : 0≤R x := mul_nonneg hr (sq_nonneg _)
    have g0 : 0≤G x := add_nonneg hl hr
    by_cases hχ : χ x=0
    · have f0 : 0≤F x := Set.indicator_nonneg (fun _ _=>sq_nonneg _) _
      simp only [A,hχ,zero_mul]
      positivity
    have v (q : ℝ) (hq : |q|≤a) : |U x-(m+q)|≤M+a := by
      have hh := abs_sub (U x-m) q
      rw [show U x-(m+q)=U x-m-q by ring]
      exact hh.trans (add_le_add (cap x hχ) hq)
    have use (s T γ : ℝ) (off : |T-s|≤E) (wing : 1≤γ) :
        χ x*(U x-T)^2≤2*(γ*(U x-s)^2+E^2*γ) := by
      have Y : (T-s)^2≤E^2 := sq_le_sq.mpr (off.trans (le_abs_self E))
      have X : (U x-T)^2≤2*((U x-s)^2+(T-s)^2) := by
        nlinarith only [sq_nonneg ((U x-s)+(T-s))]
      calc
        _ ≤ (U x-T)^2 := by
          simpa using mul_le_mul_of_nonneg_right (range x).2 (sq_nonneg (U x-T))
        _ ≤ 2*((U x-s)^2+E^2) := by linarith only [X,Y]
        _ ≤ 2*(γ*((U x-s)^2+E^2)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) wing) (by norm_num)
        _ = _ := by ring
    by_cases inner : |x-z|≤c
    · have hm : x∈I := by
        obtain ⟨h₁,h₂⟩ := abs_le.mp inner
        exact ⟨by linarith only [h₁],by linarith only [h₂]⟩
      have qa : |(if x≤z then m+a else m-a)-m|≤a := by
        by_cases hx : x≤z
        · rw [ite_eq_left hx,add_sub_cancel_left,abs_of_nonneg ap]
        · rw [ite_eq_right hx,show m-a-m= -a by ring,abs_neg,abs_of_nonneg ap]
      have hh : |U x-(if x≤z then m+a else m-a)|≤M+a := by
        have H := v ((if x≤z then m+a else m-a)-m) qa
        rwa [show m+((if x≤z then m+a else m-a)-m)=(if x≤z then m+a else m-a) by ring] at H
      have bb : A x≤(M+a)^2 := by
        apply (mul_le_mul_of_nonneg_right (range x).2 (sq_nonneg _)).trans
        simpa only [one_mul] using sq_le_sq.mpr (hh.trans (le_abs_self _))
      dsimp only [F]
      rw [indicator_of_mem hm]
      nlinarith only [bb,l0,r0,mul_nonneg (sq_nonneg E) g0]
    · have N : x∉I := by
        intro hx
        have Lx := hx.1; have Rx := hx.2
        apply inner
        exact abs_le.mpr ⟨by linarith only [Lx],by linarith only [Rx]⟩
      dsimp only [F,A]
      rw [indicator_of_notMem N,zero_add]
      obtain ⟨wl,wr⟩ := wings x hχ (lt_of_not_ge inner)
      by_cases hx : x≤z
      · rw [ite_eq_left hx]
        have H := use sL (m+a) (ζL x) lr.1 (wl hx)
        dsimp only [L,R,G] at *
        nlinarith only [H,r0,mul_nonneg (sq_nonneg E) hr]
      · rw [ite_eq_right hx]
        have H := use sR (m-a) (ζR x) lr.2 (wr (lt_of_not_ge hx))
        dsimp only [L,R,G] at *
        nlinarith only [H,l0,mul_nonneg (sq_nonneg E) hl]
  have cost := integral_mono main ((fI.add ((lI.add rI).const_mul 2)).add (gI.const_mul (2*E^2))) point
  change (∫ x,A x)≤∫ x,F x+2*(L x+R x)+2*E^2*G x at cost
  rw [integral_add (f:=fun x=>F x+2*(L x+R x)) (g:=fun x=>2*E^2*G x)
    (fI.add ((lI.add rI).const_mul 2)) (gI.const_mul (2*E^2)),
    integral_add (f:=F) (g:=fun x=>2*(L x+R x)) fI ((lI.add rI).const_mul 2),
    integral_const_mul,integral_const_mul,integral_add (f:=L) (g:=R) lI rI] at cost
  have iF : (∫ x,F x)=2*c*(M+a)^2 := by
    dsimp only [F,I]
    rw [integral_indicator measurableSet_Icc,integral_const,measureReal_def,Measure.restrict_apply_univ,Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith only [cp] : 0≤z+c-(z-c)),smul_eq_mul]
    ring
  rw [iF] at cost
  have H := (abs_le.mp repl).2
  dsimp only [A,L,R,G] at cost
  linarith only [cost,H]

end KS.Stability
