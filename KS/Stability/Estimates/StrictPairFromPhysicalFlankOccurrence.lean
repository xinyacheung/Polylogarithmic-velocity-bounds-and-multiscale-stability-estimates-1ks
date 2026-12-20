import KS.Stability.Flanks.MacroPhysicalFlankLocalToFull
import KS.Stability.Estimates.SignedMacroDeepReceiver
import KS.Stability.Estimates.SignedMacroRemainderScale
import KS.Stability.JointWalls.StrictPairFromDeep
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- A measured statement on a fixed multiple of the local drift distance
is sufficient for the original all-time estimate. No count is taken over
all possible spatial positions of a long receiving wall. -/
theorem strict_pair_from_physical_flank_occurrence_at_floor (R : ℝ≥0) :
    let κ : ℝ:=1/10000000000
    let α : ℝ:=3/10000000000
    let d : ℝ:=100000000000000
    ∃ Γ floor₀ : ℝ,1≤Γ ∧ 1<floor₀ ∧ ∀ floor : ℝ,floor₀≤floor →
    ((∀ φ hφ,‖h1D1 φ‖≤(R:ℝ) → ∀ V₀ i,let A:=scaleAmplitude V₀ (κ/2000)
      let V:=A i
      let T:=(V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)*V^((1/2:ℝ)/3000)
      1≤V₀ → floor≤V → MacroPhysicalFlankOccurrence (φ:=φ) (hφ:=hφ) A i d α κ T (4096*Γ*(V*T))) →
    ∃ C β : ℝ,0<C ∧ 0≤β ∧ ∀ (T : ℝ≥0) (V W : RealH3),
      ‖h1D1 (h3ToH1 V.val)‖≤(R:ℝ) → ‖h1D1 (h3ToH1 W.val)‖≤(R:ℝ) →
      ∀ t : TimeInterval T,h2N2 (h3D1ToH2 (finiteH3HeightSolutionMap T V t)-h3D1ToH2 (finiteH3HeightSolutionMap T W t))≤
        C*Real.exp (β*t.val)*h2N2 (h3D1ToH2 (V.val-W.val))) := by
  intro κ α d
  have hk : 0<κ:=by norm_num [κ]
  have hk1 : κ≤1:=by norm_num [κ]
  have D1 : 1≤d:=by norm_num [d]
  have budget : 4+κ<d*(κ/2000):=by norm_num [κ,d]
  have ha : 0<α:=by norm_num [α]
  obtain ⟨ct,cp,pair⟩:=joint_wall_strict_pair_from_deep R hk hk1 D1 budget ha
    (by norm_num [κ,α]) (by norm_num [κ,α])
  obtain ⟨Γ,m,gp,hm,shortWindow⟩:=macro_physical_flank_local_to_full d D1 budget
  obtain ⟨γ,m₁,γp,_,long⟩:=signed_macro_deep_receiver hk hk1 D1 budget ha
  obtain ⟨cut,limit⟩:=Filter.eventually_atTop.1 (signed_macro_remainder_scale (d:=d) (κ:=κ) cp γp (by norm_num [d,κ]))
  let floor:=max m (max m₁ cut)
  have f1 : 1<floor:=hm.trans_le (le_max_left ..)
  refine ⟨Γ,floor,gp,f1,?_⟩
  intro threshold large occur
  apply pair threshold 1 (f1.le.trans large) zero_le_one
  intro φ hφ low V₀ i A V₁ active
  have m0: m≤A i:=(le_max_left ..).trans (large.trans active)
  have m1: m₁≤A i:=(le_max_left ..).trans ((le_max_right ..).trans (large.trans active))
  have th: cut≤A i:=(le_max_right ..).trans ((le_max_right ..).trans (large.trans active))
  have Vpos:=zero_lt_one.trans (hm.trans_le m0)
  have short:=shortWindow V₀ i V₁ m0 (occur φ hφ low V₀ i V₁ active)
  let k:=(2*A i)^(1/3:ℝ)
  have kp : 1≤k:=Real.one_le_rpow (by linarith only [hm,m0] : 1≤2*A i) (by norm_num)
  have cube : k^3=2*A i:=by dsimp only [k];rw [←Real.rpow_natCast _ 3,←Real.rpow_mul (by positivity)];norm_num
  have sl:=limit (A i) th
  exact long V₀ i _ _ k γ 1 sl.1 V₁ m1 kp cube le_rfl (by simpa only [one_mul] using sl.2) short

theorem strict_pair_from_physical_flank_occurrence (R : ℝ≥0) :
    let κ : ℝ:=1/10000000000
    let α : ℝ:=3/10000000000
    let d : ℝ:=100000000000000
    ∃ Γ floor : ℝ,1≤Γ ∧ 1<floor ∧
    ((∀ φ hφ,‖h1D1 φ‖≤(R:ℝ) → ∀ V₀ i,let A:=scaleAmplitude V₀ (κ/2000)
      let V:=A i
      let T:=(V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)*V^((1/2:ℝ)/3000)
      1≤V₀ → floor≤V → MacroPhysicalFlankOccurrence (φ:=φ) (hφ:=hφ) A i d α κ T (4096*Γ*(V*T))) →
    ∃ C β : ℝ,0<C ∧ 0≤β ∧ ∀ (T : ℝ≥0) (V W : RealH3),
      ‖h1D1 (h3ToH1 V.val)‖≤(R:ℝ) → ‖h1D1 (h3ToH1 W.val)‖≤(R:ℝ) →
      ∀ t : TimeInterval T,h2N2 (h3D1ToH2 (finiteH3HeightSolutionMap T V t)-h3D1ToH2 (finiteH3HeightSolutionMap T W t))≤
        C*Real.exp (β*t.val)*h2N2 (h3D1ToH2 (V.val-W.val))) := by
  intro κ α d
  obtain ⟨Γ,floor,gp,hf,H⟩:=strict_pair_from_physical_flank_occurrence_at_floor R
  exact ⟨Γ,floor,gp,hf,H floor le_rfl⟩

end KS.Stability
