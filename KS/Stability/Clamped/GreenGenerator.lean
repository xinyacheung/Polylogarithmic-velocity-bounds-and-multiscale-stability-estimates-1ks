import KS.Stability.Clamped.GreenLower
import KS.Stability.PhysicalSpace.ActualClampedEnergySolution
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology
namespace KS.Stability
variable {T : ℝ≥0}

noncomputable def greenGenerator (d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (b c : C(TimeInterval T,CellCoeffs)) : C(TimeInterval T,CellL2 →L[ℝ] CellL2) := by
  let k := fun t => -(d t)⁻¹^4
  have hk : Continuous k := ((d.continuous.inv₀ (fun t => (hd t).ne')).pow 4).neg
  exact ⟨fun t => k t • ContinuousLinearMap.id ℝ CellL2 + greenLower d hd b c t,
    (hk.smul (continuous_const : Continuous (fun _ : TimeInterval T => ContinuousLinearMap.id ℝ CellL2))).add (greenLower d hd b c).continuous⟩

theorem green_weak_data (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t) (v e M : ℝ) (f : CellL2)
    (W : ClampedEvolution φ hφ s l d v e M f) (b c : C(TimeInterval T,CellCoeffs))
    (hc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y = -(v+e*y.val-physicalKSHeightSlope φ hφ (s+t.val) (l t+d t*y.val))/d t ∧
      c t y = deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y.val)-e/(2*d t))
    (q : C(ℝ,ℝ)) (t : TimeInterval T) :
    inner ℝ (cellResolvent (W.path t)-cellResolvent f) (cellRestrict q) =
      ∫ r in (0:ℝ)..t.val,inner ℝ (W.path (projIcc 0 T.val T.property r))
        (greenGenerator d hd b c (projIcc 0 T.val T.property r) (cellRestrict q)) := by
  let x := cellRestrict q
  let g := cellGreen q
  obtain ⟨hg,h0,h1,d0,d1,_⟩ := clamped_green_inverse q.continuous
  have rep : ClampedRep (cellResolvent x) g := by
    refine ⟨hg.of_le (by decide),h0,h1,d0,d1,?_⟩
    change g =ᵐ[cellMeasure] cellResolventJet 0 (by decide) (cellRestrict q)
    rw [resolvent_on_continuous]
    simpa only [iteratedDeriv_zero] using (green_jet_rep 0 (by decide) q).symm
  obtain ⟨G,hG,H⟩ := W.equation _ g rep hg
  have eqn (t : TimeInterval T) : G t = greenGenerator d hd b c t x :=
    Lp.ext ((hG t).trans (green_lower_action φ hφ s l d hd b c v e hc q t).symm)
  rw [inner_sub_left,resolvent_symmetric,resolvent_symmetric]
  refine (H t).trans (intervalIntegral.integral_congr (fun r _ => ?_))
  exact congrArg (inner ℝ _) (eqn _)

end KS.Stability