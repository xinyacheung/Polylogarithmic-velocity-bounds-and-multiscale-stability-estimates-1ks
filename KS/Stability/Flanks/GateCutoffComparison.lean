import KS.Stability.Flanks.GateComparison
import KS.Stability.Flanks.ShapeCutoff
open Set MeasureTheory Filter SchwartzMap
namespace KS.Stability

/-- At the actual mark, compare the selected squared main cutoff to
the two actual sampled endpoint variances. All weights and their
support at this time are determined by h,V,rad and the mark. -/
theorem macro_flank_gate_cutoff_comparison (Φ : ℝ→ℝ) {Z : ℝ} (zp : 0≤Z)
    (cf : Continuous Φ) (wave : ∀ y,|Φ y|≤Z)
    (dint : Integrable (fun y=>|Φ y-(if y≤0 then 1 else -1)|)) :
    ∃ B : ℝ,1≤B ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {t z V h rad k l r : ℝ},
    0<t → 1≤V → 0<h → 1≤h*V → ∀ rp : 0<rad,40*h*V≤rad → 0<k → k^3≤V → l≤r →
    let m:=physicalTwoFlankCenter φ hφ rad rp t z
    let A:=physicalTwoFlankHalfJump φ hφ rad rp t z
    let L:=physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel rad rp.ne') z) t
    let R:=physicalKSFlankSample φ hφ (centeredLinearizedHeightKernel (physicalFlankKernel (-rad) (neg_ne_zero.mpr rp.ne')) z) t
    let U:=physicalKSHeightSlope φ hφ t
    let ψ:=macroFlankShapeCutoff rad z
    let η:=deepWingAsymmetricCutoff (8*h*V) (3*rad/5)
    A=k^3 → (∀ x,|x-z|≤2*rad → |U x-m|≤2*V) →
    (∫ x in l..r,(ψ x)^2*(U x-(m+k^3*Φ (k*(x-z))))^2/2)≤B*(h*V)*V^2+
      (∫ x,η (z-x)*(U x-L)^2)+(∫ x,η (x-z)*(U x-R)^2) := by
  obtain ⟨B,hB,price⟩:=macro_flank_gate_comparison Φ zp cf wave dint
  obtain ⟨_,_,test⟩:=macro_flank_shape_cutoff
  refine ⟨B,hB,?_⟩
  intro φ hφ t z V h rad k l r tp V1 hp hV rp wide kp kV lr m A L R U ψ η amp cap
  have vp:=zero_lt_one.trans_le V1
  obtain ⟨smooth,ck,range,_,off,_,cover,_⟩:=test rp hp vp wide z
  have shape:=deepWingAsymmetricCutoff_fields (ρ:=8*h*V) (W:=3*rad/5) (by positivity) (by positivity)
    (by linarith only [wide,mul_pos hp vp])
  obtain ⟨ec,ep,_,eo,_⟩:=shape
  have pos : 0≤4*(3*rad/5):=by positivity
  have el : HasCompactSupport (fun x=>η (z-x)):=HasCompactSupport.intro (K:=Icc (z-4*(3*rad/5)) (z+4*(3*rad/5))) isCompact_Icc (by
    intro x hx;apply eo;intro hy;apply hx;constructor <;> linarith only [hy.1,hy.2,pos,mul_pos hp vp])
  have er : HasCompactSupport (fun x=>η (x-z)):=HasCompactSupport.intro (K:=Icc (z-4*(3*rad/5)) (z+4*(3*rad/5))) isCompact_Icc (by
    intro x hx;apply eo;intro hy;apply hx;constructor <;> linarith only [hy.1,hy.2,pos,mul_pos hp vp])
  have ck₂ : HasCompactSupport (fun x=>(ψ x)^2):=by simpa only [pow_two,Pi.mul_def] using ck.mul_right (f':=ψ)
  exact price tp V1 hV rp kp kV lr amp (fun x=>(ψ x)^2) (fun x=>η (z-x)) (fun x=>η (x-z))
    (smooth.continuous.pow 2) ck₂ (ec.continuous.comp (continuous_const.sub continuous_id))
    (ec.continuous.comp (continuous_id.sub continuous_const)) el er
    (fun x=>⟨sq_nonneg _,pow_le_one₀ (range x).1 (range x).2⟩)
    (fun x=>⟨(ep _).1,(ep _).1⟩) (fun x nonzero=>cover x (fun e=>nonzero (by change (macroFlankShapeCutoff rad z x)^2=0;rw [e];norm_num))) (by
      intro x nonzero;apply cap
      exact le_of_not_gt (fun more=>nonzero (by change (macroFlankShapeCutoff rad z x)^2=0;rw [off x more.le];norm_num)))
end KS.Stability
