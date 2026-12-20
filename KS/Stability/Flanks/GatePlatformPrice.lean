import KS.Stability.Flanks.WingSamplePrice
import KS.Stability.Flanks.GateCutoffComparison
open Set MeasureTheory Filter SchwartzMap
namespace KS.Stability

/-- The gate-transition competitor is centered at the actual lab mark.
Its full observed cost uses exactly the two scheduled Galilean integrals. -/
theorem macro_flank_gate_platform_price (Φ : ℝ→ℝ) {Z : ℝ} (zp : 0≤Z)
    (cf : Continuous Φ) (wave : ∀ y,|Φ y|≤Z)
    (dint : Integrable (fun y=>|Φ y-(if y≤0 then 1 else -1)|)) :
    ∃ B : ℝ,1≤B ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {t rad h V k D : ℝ},0<t → ∀ rp : 0<rad,0<h → 1≤V → 1≤h*V → 40*h*V≤rad →
    0<k → k^3≤V → 0≤D → (∀ y,|(unitFlankKernel y).re|≤D) →
    ∀ p epoch z mL mR c d l r : ℝ,c≤d → l≤r → Icc (z-3*rad) (z+3*rad)⊆Icc c d →
    let o:=p*(t-epoch)
    let lab:=z+o
    let U:=physicalKSHeightSlope φ hφ t
    let v:=physicalKSGalileanVelocity φ hφ p epoch t
    let m:=physicalTwoFlankCenter φ hφ rad rp t lab
    let ψ:=macroFlankShapeCutoff rad lab
    let η:=deepWingAsymmetricCutoff (8*h*V) (3*rad/5)
    physicalTwoFlankHalfJump φ hφ rad rp t lab=k^3 →
    (∀ x,|x-lab|≤2*rad → |U x-m|≤2*V) →
    (∫ x in l..r,(ψ x)^2*(U x-(m+k^3*Φ (k*(x-lab))))^2/2)≤B*(h*V)*V^2+
      (2+12*D)*((∫ x in c..d,η (-(x-z))*(v x-mL)^2)+(∫ x in c..d,η (x-z)*(v x-mR)^2)) := by
  obtain ⟨B,hB,price⟩:=macro_flank_gate_cutoff_comparison Φ zp cf wave dint
  refine ⟨B,hB,?_⟩
  intro φ hφ t rad h V k D tp rp hp V1 hV wide kp amp dp cap p epoch z mL mR c d l r cd lr guard o lab U v m ψ η jump inner
  have vp:=zero_lt_one.trans_le V1
  have left:=macro_flank_wing_sample_price φ hφ tp rp hp vp wide rp.ne' (s:= -1)
    (Or.inl ⟨rfl,rfl⟩) dp cap p epoch z mL c d cd guard
  have right:=macro_flank_wing_sample_price φ hφ tp rp hp vp wide (neg_ne_zero.mpr rp.ne') (s:=1)
    (Or.inr ⟨rfl,rfl⟩) dp cap p epoch z mR c d cd guard
  have cost:=price (φ:=φ) (hφ:=hφ) (z:=lab) tp V1 hp hV rp wide kp amp lr jump inner
  simp only [neg_one_mul,one_mul] at left right
  have a1 (y : ℝ) : -(y-o-z)=lab-y:=by dsimp only [lab];ring
  have a2 (y : ℝ) : y-o-z=y-lab:=by dsimp only [lab];ring
  dsimp only [lab,o] at a1 a2
  simp only [a2] at left right
  simp only [neg_sub] at left ⊢
  dsimp only [U,m,ψ,v,η,lab,o] at *
  linarith only [left,right,cost]
end KS.Stability
