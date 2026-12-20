import KS.Stability.Reverse.JointActualFiniteWingPhase
import KS.Stability.Reverse.JointLocalWingDepth
open Set MeasureTheory SchwartzMap
namespace KS.Stability
/-- The measured phase uses only the true two-foot spread on its two wings.
The finite height gap needed by integration by parts is paid by that spread. -/
theorem reverse_joint_actual_wing_phase_from_split :
    ∃ B≥(0:ℝ),∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      {t h k z c W R H r M Z K speed lo hi L J : ℝ},
    0<t → 0<h → lo≤hi → 0<L → 0<k → 0≤c → c≤W → 0<W → W≤R → R≤H → ∀ (rp : 0<r), c≤r → 2*r≤H →
    0≤M → 0≤Z → 0≤K →
    ∀ (Φ χ : ℝ→ℝ),Continuous Φ → ContDiff ℝ 1 χ → HasCompactSupport χ →
    (∀ x,χ x∈Icc (0:ℝ) 1) → (∀ x,|x-z|≤W → χ x=1) → (∀ x,R < |x-z| → χ x=0) →
    (∀ y,|Φ y|≤Z) → Integrable (fun y => |Φ y-(if y≤0 then 1 else -1)|) →
    let U := physicalKSHeightSlope φ hφ t
    let Hs := fun x => physicalKSHeight φ hφ t x-speed*x
    let D := L*h*K
    let m := physicalTwoFlankCenter φ hφ r rp t z
    let a := physicalTwoFlankHalfJump φ hφ r rp t z
    let g := a-(K+D*(B/r))
    let Q := fun Y => ∫ x,χ x*(U x-m-a*Φ (k*(x-Y)))^2
    let C := a*(2*(2*M)+a*(Z+1))*k⁻¹*(∫ y,|Φ y-(if y≤0 then 1 else -1)|)
    let T := 2+∫ x,|deriv χ x|
    let E := (2*M+g)*c+D*T
    (∀ x,|x-z|≤H → |U x-speed|≤M) →
    (∀ x∈Icc lo hi,∀ y∈Icc lo hi,|Hs x-Hs y|≤L*|x-y|) →
    (∀ x∈Ioo lo hi,∀ y∈Ioo lo hi,|U x-U y|≤J*|x-y|) →
    Icc (z-H) (z+H)⊆Ioo (lo+4*h*L) (hi-4*h*L) →
    (∀ v∈({(z+c,z+H),(z-H,z-c)} : Set (ℝ×ℝ)),
      ∀ x∈Icc (v.1-h*L) (v.2+h*L),∀ y∈Icc (v.1-h*L) (v.2+h*L),
      ∀ a'∈Icc lo hi,∀ b'∈Icc lo hi,
      (∀ w∈Icc lo hi,shallowForesightAction Hs h x a'≤shallowForesightAction Hs h x w) →
      (∀ w∈Icc lo hi,shallowForesightAction Hs h y b'≤shallowForesightAction Hs h y w) →
      |(x-a')/h-(y-b')/h|≤K) →
    0<g → 2*C<4*a*(g*W-E) →
    (∃ ξ,∀ y,Q ξ≤Q y) ∧ ∀ ξ,Q ξ≤Q z → |ξ-z|<W ∧ 4*a*g*|ξ-z|≤4*a*E+2*C := by
  obtain ⟨B,hB,phase⟩ := reverse_joint_actual_finite_wing_phase
  refine ⟨B,hB,?_⟩
  intro φ hφ t h k z c W R H r M Z K speed lo hi L J ht hp ab lp kp cp cW wp WR RH rp cr rH mp zp Kp Φ χ cf cw ck range flat off wave dint U Hs D m a g Q C T E cap lip ul room os gp high
  have dp : 0≤D := mul_nonneg (mul_nonneg lp.le hp.le) Kp
  apply phase φ hφ ht hp ab lp kp cp cW wp WR RH rp cr rH mp dp zp Kp Φ χ cf cw ck range flat off wave dint cap lip ul room ?_ os gp high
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

end KS.Stability
