import KS.Stability.Reverse.JointLocalPhysicalWing
import KS.Stability.Reverse.JointFiniteSampledPhase
open Set MeasureTheory SchwartzMap
namespace KS.Stability
/-- True sampled phase from true finite-foot oscillation on the two Galilean wings. -/
theorem reverse_joint_actual_finite_wing_phase :
    ∃ B≥(0:ℝ),∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      {t h k z c W R H r M D Z K speed lo hi L J : ℝ},
    0<t → 0<h → lo≤hi → 0<L → 0<k → 0≤c → c≤W → 0<W → W≤R → R≤H → ∀ (rp : 0<r), c≤r → 2*r≤H →
    0≤M → 0≤D → 0≤Z → 0≤K →
    ∀ (Φ χ : ℝ→ℝ),Continuous Φ → ContDiff ℝ 1 χ → HasCompactSupport χ →
    (∀ x,χ x∈Icc (0:ℝ) 1) → (∀ x,|x-z|≤W → χ x=1) → (∀ x,R < |x-z| → χ x=0) →
    (∀ y,|Φ y|≤Z) → Integrable (fun y => |Φ y-(if y≤0 then 1 else -1)|) →
    let U := physicalKSHeightSlope φ hφ t
    let Hs := fun x => physicalKSHeight φ hφ t x-speed*x
    let C₀ := twoFootEnvelopeIn Hs h lo hi
    let Δ := fun x => Hs x-C₀ x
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
    (∀ x,c≤|x-z| → |x-z|≤H → |Δ x|≤D) →
    (∀ v∈({(z+c,z+H),(z-H,z-c)} : Set (ℝ×ℝ)),
      ∀ x∈Icc (v.1-h*L) (v.2+h*L),∀ y∈Icc (v.1-h*L) (v.2+h*L),
      ∀ a'∈Icc lo hi,∀ b'∈Icc lo hi,
      (∀ w∈Icc lo hi,shallowForesightAction Hs h x a'≤shallowForesightAction Hs h x w) →
      (∀ w∈Icc lo hi,shallowForesightAction Hs h y b'≤shallowForesightAction Hs h y w) →
      |(x-a')/h-(y-b')/h|≤K) →
    0<g → 2*C<4*a*(g*W-E) →
    (∃ ξ,∀ y,Q ξ≤Q y) ∧ ∀ ξ,Q ξ≤Q z → |ξ-z|<W ∧ 4*a*g*|ξ-z|≤4*a*E+2*C := by
  obtain ⟨B,hB,phase⟩ := reverse_joint_finite_sampled_phase
  refine ⟨B,hB,?_⟩
  intro φ hφ t h k z c W R H r M D Z K speed lo hi L J ht hp ab lp kp cp cW wp WR RH rp cr rH mp dp zp Kp Φ χ cf cw ck range flat off wave dint U Hs C₀ Δ m a g Q C T E cap lip ul room depth os gp high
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
      · exact Icc_subset_Icc (by dsimp; linarith only [cp,cW,WR,RH]) le_rfl
      · rcases Set.mem_singleton_iff.mp e with rfl
        exact Icc_subset_Icc le_rfl (by dsimp; linarith only [cp,cW,WR,RH])
    have low := (reverse_joint_local_physical_wing Hs V ab hp lp lip (fun x _ => hd x) vl
      (sub.trans room) (os d hit)).2
    intro x hx y hy
    dsimp only [P]; rw [add_sub_add_right_eq_sub]; exact low y hy x hx
  exact phase φ hφ P Δ ht kp cp cW wp WR RH rp cr rH mp dp zp Kp Φ χ cf cw ck range flat off
    wave dint cap cont dphase depth (spread (z+c,z+H) (by simp)) (spread (z-H,z-c) (by simp)) gp high

end KS.Stability

