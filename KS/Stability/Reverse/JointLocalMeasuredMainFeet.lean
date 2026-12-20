import KS.Stability.Reverse.JointLocalMeasuredJump
import KS.Stability.Reverse.JointLocalMainJump
import KS.Stability.Reverse.JointActualWingPhaseFromSplit
open Set MeasureTheory SchwartzMap
namespace KS.Stability

/-- The measured physical half-jump is bounded below by the jump of any
two finite minimizing feet at the central receiver, up to three explicit errors. -/
theorem reverse_joint_local_measured_main_feet :
    ∃ B≥(0:ℝ),∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (G : ℝ→ℝ) {t z c H r h T L J K speed lo hi d E v w : ℝ},
    0<t → lo≤hi → 0<h → 0<T → 0<L → 0<d → 0≤E → 0≤K → h*L<c → ∀ (rp : 0<r), c≤r → 2*r≤H →
    let U := physicalKSHeightSlope φ hφ t
    let Hs := fun x => physicalKSHeight φ hφ t x-speed*x
    let C₀ := twoFootEnvelopeIn Hs h lo hi
    let _Δ := fun x => Hs x-C₀ x
    let D := L*h*K
    let fee := (c+h*L)/(h+T)+4*E/d+2*d/h
    ContinuousOn G (Icc lo hi) →
    (∀ x∈Icc lo hi,∀ y∈Icc lo hi,|Hs x-Hs y|≤L*|x-y|) →
    (∀ x∈Ioo lo hi,∀ y∈Ioo lo hi,|U x-U y|≤J*|x-y|) →
    Icc (z-H) (z+H)⊆Ioo (lo+4*h*L) (hi-4*h*L) →
    (∀ x∈Icc (z-c-h*L) (z+c+h*L),
      |finiteProtectedHLValue Hs lo hi h x-finiteProtectedHLValue G lo hi (h+T) x|≤E) →
    v∈Icc lo hi → w∈Icc lo hi →
    (∀ q∈Icc lo hi,shallowForesightAction Hs h z v≤shallowForesightAction Hs h z q) →
    (∀ q∈Icc lo hi,shallowForesightAction Hs h z w≤shallowForesightAction Hs h z q) →
    (∀ q∈({(z+c,z+H),(z-H,z-c)} : Set (ℝ×ℝ)),
      ∀ x∈Icc (q.1-h*L) (q.2+h*L),∀ y∈Icc (q.1-h*L) (q.2+h*L),
      ∀ v∈Icc lo hi,∀ w∈Icc lo hi,
      (∀ f∈Icc lo hi,shallowForesightAction Hs h x v≤shallowForesightAction Hs h x f) →
      (∀ f∈Icc lo hi,shallowForesightAction Hs h y w≤shallowForesightAction Hs h y f) →
      |(x-v)/h-(y-w)/h|≤K) →
    ((z-v)/h-(z-w)/h)/2-fee-(K+D*(B/r))≤physicalTwoFlankHalfJump φ hφ r rp t z := by
  obtain ⟨B,hB,measured⟩ := reverse_joint_local_measured_jump
  refine ⟨B,hB,?_⟩
  intro φ hφ G t z c H r h T L J K speed lo hi d E v w ht ab hp Tp lp dp Ep Kp gap rp cr rH U Hs C₀ Δ D fee gc lip ul room close vI wI vm wm os
  have cp := (mul_pos hp lp).le.trans gap.le
  have cH : c≤H := by linarith only [cr,rH,rp]
  let V := fun x => U x-speed
  let P := fun x => deriv C₀ x+speed
  have hd (x : ℝ) : HasDerivAt Hs (V x) x := by
    have d := ((physicalKSHeight_derivative_laws φ hφ ht x).1.fun_sub ((hasDerivAt_id x).const_mul speed))
    simpa only [mul_one,id_eq] using d
  have vl (x : ℝ) (hx : x∈Ioo lo hi) (y : ℝ) (hy : y∈Ioo lo hi) : |V x-V y|≤J*|x-y| := by
    dsimp only [V]; rw [sub_sub_sub_cancel_right]; exact ul x hx y hy
  let box := Ioo (lo+4*h*L) (hi-4*h*L)
  have rg := finiteTwoFoot_local_slope_lipschitz ab hp lp.le lip (fun x _ => hd x) vl
  have spos : 0≤max J h⁻¹ := (inv_nonneg.mpr hp.le).trans (le_max_right ..)
  have pv : LipschitzOnWith ⟨max J h⁻¹,spos⟩ (deriv C₀) box :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      change |deriv C₀ x-deriv C₀ y|≤max J h⁻¹*|x-y|
      exact rg.2 x hx y hy
  have cont : ContinuousOn P (Icc (z-H) (z+H)) := (pv.continuousOn.mono room).add continuousOn_const
  have dphase (x : ℝ) (cx : c≤|x-z|) (xH : |x-z|≤H) : HasDerivAt Δ (U x-P x) x := by
    have hx : x∈Icc (z-H) (z+H) := ⟨by linarith [(abs_le.mp xH).1],by linarith [(abs_le.mp xH).2]⟩
    have A := (hd x).fun_sub ((rg.1 x (room hx)).1.hasDerivAt)
    have e : V x-deriv C₀ x=U x-P x := by dsimp only [V,P]; ring
    rwa [←e]
  have spread (d : ℝ×ℝ) (hit : d∈({(z+c,z+H),(z-H,z-c)} : Set (ℝ×ℝ))) :
      ∀ x∈Icc d.1 d.2,∀ y∈Icc d.1 d.2,|P y-P x|≤K := by
    have sub : Icc d.1 d.2⊆Icc (z-H) (z+H) := by
      rcases Set.mem_insert_iff.mp hit with rfl|e
      · exact Icc_subset_Icc (by dsimp; linarith only [cp,cH]) le_rfl
      · rcases Set.mem_singleton_iff.mp e with rfl
        exact Icc_subset_Icc le_rfl (by dsimp; linarith only [cp,cH])
    have low := (reverse_joint_local_physical_wing Hs V ab hp lp lip (fun x _ => hd x) vl
      (sub.trans room) (os d hit)).2
    intro x hx y hy
    dsimp only [P]; rw [add_sub_add_right_eq_sub]; exact low y hy x hx
  have depth : ∀ x,c≤|x-z| → |x-z|≤H → |Δ x|≤D := by
    intro x cx xH
    have xx : x∈Icc (z-H) (z+H) := ⟨by linarith only [(abs_le.mp xH).1],by linarith only [(abs_le.mp xH).2]⟩
    have ix := room xx
    have hd : HasDerivAt Hs (U x-speed) x := by
      simpa only [mul_one,id_eq] using ((physicalKSHeight_derivative_laws φ hφ ht x).1.fun_sub ((hasDerivAt_id x).const_mul speed))
    obtain ⟨p,_,support⟩ := twoFootEnvelopeIn_has_supporting_parabola ab hp lp lip ⟨ix.1.le,ix.2.le⟩ hd
    apply reverse_joint_local_wing_depth Hs ab hp lp Kp lip ix support
    have bound := abs_le.mp (finiteTwoFoot_supporting_slope_abs_le ab hp lp lip ix support)
    have pl := mul_le_mul_of_nonneg_left bound.1 hp.le
    have pr := mul_le_mul_of_nonneg_left bound.2 hp.le
    let X := x+h*p
    have wing (v : ℝ×ℝ) (hv : v∈({(z+c,z+H),(z-H,z-c)} : Set (ℝ×ℝ))) (hx : x∈Icc v.1 v.2) :=
      os v hv X (show X∈Icc (v.1-h*L) (v.2+h*L) by dsimp only [X]; constructor <;> nlinarith only [pl,pr,hx.1,hx.2])
        X (show X∈Icc (v.1-h*L) (v.2+h*L) by dsimp only [X]; constructor <;> nlinarith only [pl,pr,hx.1,hx.2])
    rcases le_total z x with le|le
    · rw [abs_of_nonneg (sub_nonneg.mpr le)] at cx
      exact wing (z+c,z+H) (by simp) ⟨by dsimp; linarith only [cx],xx.2⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr le)] at cx
      exact wing (z-H,z-c) (by simp) ⟨xx.1,by dsimp; linarith only [cx]⟩
  have hc : ContinuousOn Hs (Icc lo hi) :=
    (show LipschitzOnWith ⟨L,lp.le⟩ Hs (Icc lo hi) from LipschitzOnWith.of_dist_le_mul lip).continuousOn
  have lr := reverse_joint_local_main_jump Hs G V ab hp Tp lp dp Ep gap hc gc lip (fun x _ => hd x) vl
    ((Icc_subset_Icc (show z-H≤z-c by linarith) (show z+c≤z+H by linarith)).trans room) close vI wI vm wm
  have vP : (z-v)/h+speed-fee≤P (z-c) := by dsimp only [P]; linarith only [lr.1]
  have wP : P (z+c)≤(z-w)/h+speed+fee := by dsimp only [P]; linarith only [lr.2]
  simpa only [add_sub_add_right_eq_sub] using measured φ hφ P Δ ht cp rp cr rH
    (mul_nonneg (mul_nonneg lp.le hp.le) Kp) Kp cont dphase depth
    (spread (z+c,z+H) (by simp)) (spread (z-H,z-c) (by simp)) vP wP

end KS.Stability
