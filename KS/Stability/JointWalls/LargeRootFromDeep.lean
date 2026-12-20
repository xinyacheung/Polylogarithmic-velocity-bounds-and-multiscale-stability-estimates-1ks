import KS.Stability.JointWalls.PhysicalReceiverStep
import KS.Stability.JointWalls.LargeRootReceiverGrid
import KS.Stability.JointWalls.TerminalReceiverGrid
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
set_option maxHeartbeats 3200000 in
/-- Uniform physical deep propagation on actual clamped complete windows
suffices for the unrestricted root price. All terminal, shallow, geometry
and amplitude first-stop terms are generated on the genuine root trajectory. -/
theorem joint_wall_large_root_from_deep (R : ℝ≥0) {κ d α : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤d) (budget : 4+κ<d*(κ/2000)) (hα : 0<α) (hs : 2*κ<α) (he : 0<4/3-α-2*κ) :
    ∃ ct : ℝ,0<ct ∧ ∀ floor deep : ℝ,1≤floor → 0≤deep → ∃ m r : ℝ,1≤m ∧ 0≤r ∧
    ((∀ φ hφ,‖h1D1 φ‖≤(R:ℝ) → ∀ (V₀ : ℝ) (i : ℕ),let V:=scaleAmplitude V₀ (κ/2000)
      m≤V₀ → floor≤V i → JointWallDeepReceiverRate (φ:=φ) (hφ:=hφ) V i d α κ (ct*(V i)^(d-κ)) deep) →
    JointWallLargeRootRate R m d α κ ct r) := by
  obtain ⟨ct,K,rough,ms,tp,K0,rough0,ms1,step⟩:=joint_wall_physical_receiver_step hk hk₁ D1 budget hα hs he
  obtain ⟨Γ,mt,Γ0,mt1,terminal⟩:=joint_wall_terminal_receiver_grid hk hk₁ D1 budget hα
  refine ⟨ct,tp,?_⟩
  intro floor deep floor1 deep0
  let g:=κ/2000
  have gp : 0<g ∧ g<1:=⟨by dsimp only [g];linarith only [hk],by dsimp only [g];linarith only [hk₁]⟩
  let m:=max floor (max ms mt)
  have f1 : 1≤m:=floor1.trans (le_max_left ..)
  have mm : ms≤m:=(le_max_left ms mt).trans (le_max_right ..)
  have tm : mt≤m:=(le_max_right ms mt).trans (le_max_right ..)
  let stop:=max (m+1) (m^((1-g)⁻¹))
  have sp : 1<stop:=(show 1<m+1 by linarith only [f1]).trans_le (le_max_left ..)
  let base:=max deep (Γ*(2*stop)^(4/3:ℝ)/2)
  have base0 : 0≤base:=deep0.trans (le_max_left deep _)
  let C:=max (Real.log (9+432*192*K)/ct) (max (1/(4*ct)) rough)
  let ε:=min (d-κ) (min (g*d-κ-(1-g)*(4/3-α)) (g*(d-κ)-4/3))
  let r:=max 0 (base+(3*C)*stop^(-ε)/(1-stop^(-ε*g)))
  refine ⟨m,r,f1,le_max_left ..,?_⟩
  intro deepPay
  apply joint_wall_large_root_from_receiver_grid R m g d α κ ct r
  intro φ hφ hR V₀ high
  let V:=scaleAmplitude V₀ g
  let H:=fun i=>ct*(V i)^(d-κ)
  have V1:=f1.trans high
  obtain ⟨N,halt,active⟩:=scaleAmplitude_first_stop V1 sp gp
  have next (i : ℕ) : V (i+1)=(V i)^(1-g):=scaleAmplitude_succ V₀ g i V1
  have ready (i : ℕ) (hi : i≤N) : m≤V i:=by
    cases i with
    | zero => simpa only [V,scaleAmplitude_zero] using high
    | succ i =>
      have bound:=(le_max_right (m+1) (m^((1-g)⁻¹))).trans (active i (by omega))
      have weight:=sub_pos.mpr gp.2
      have pay:=Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans f1) _) bound weight.le
      rw [←Real.rpow_mul (zero_le_one.trans f1),inv_mul_cancel₀ weight.ne',Real.rpow_one] at pay
      rwa [next]
  have endrate : JointWallReceiverRate (φ:=φ) (hφ:=hφ) V N d α (H N) base:=by
    intro w dur G
    have cap:=terminal V₀ N w G 192 Γ stop V1 (tm.trans (ready N le_rfl)) halt.le (le_refl _) le_rfl
    exact cap.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right ..) (sub_nonneg.mpr w.ordered)))
  have root:=joint_wall_receiver_rate_recursion (φ:=φ) (hφ:=hφ) V N stop g d κ α ct 192 K rough base
    (fun i=>Real.rpow_pos_of_pos (zero_lt_one.trans_le V1) _) sp gp hk.le hα.le tp (by norm_num) K0 rough0 budget active (fun i _=>next i) endrate (by
      intro i hi x above ih w dur G
      have deepI:=deepPay φ hφ hR V₀ i high ((le_max_left ..).trans (ready i hi.le))
      have highDeep : JointWallDeepReceiverRate (φ:=φ) (hφ:=hφ) V i d α κ (H i) x:=by
        intro c len field Hc
        exact (deepI c len field Hc).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          ((le_max_left ..).trans above) (sub_nonneg.mpr c.ordered)))
      have cap:=step V₀ i x V1 (mm.trans (ready i hi.le)) (mm.trans (ready (i+1) hi))
        (base0.trans above) highDeep ih w dur G
      apply cap.trans_eq
      apply congrArg Real.exp
      ring)
  intro w dur G
  have len : w.b-w.a=H 0:=by simpa only [H,V,scaleAmplitude_zero] using dur
  exact (root w len G).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right ..) (sub_nonneg.mpr w.ordered)))
end KS.Stability