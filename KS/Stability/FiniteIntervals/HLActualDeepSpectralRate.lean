import KS.Stability.FiniteIntervals.HLActualStoppedProtection
import KS.Stability.FiniteIntervals.HLActualDeepPrefixForm
import KS.Stability.FiniteIntervals.HLTrueRateProduct
import KS.Stability.FiniteIntervals.HLReverseCanonicalEndpoints
import KS.Stability.Estimates.AccumulatedRateGronwall
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Complete physical deep-cell energy with its fourth-order bending,
ancestral gradient, excess geometry and depth gap retained for the
matched localized spectral test. The majorant may have either sign. -/
theorem finite_HL_actual_deep_spectral_rate {κ D α c₁ σ : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤D) (budget : 4+κ<D*(κ/2000)) (ha : 0<α) (hsplit : 2*κ<α)
    (hE : 0<4/3-α-2*κ) (h₁ : α+2*κ<4*c₁/3) (h₃ : α+2*κ+8*c₁<27*σ) :
    ∃ E₀ m : ℝ,0≤E₀ ∧ 1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {T : ℝ≥0}
    {M : ℝ} (V₀ : ℝ) (n : ℕ),let A:=scaleAmplitude V₀ (κ/2000)
    ∀ (p : (i : Fin (n+1)) → HLProtectedReceiver φ hφ (A i.val) D α)
    (s : ℝ) (U : CanonicalWallCell φ hφ s T M) (g : CellL2),
    let j:=fun i=>(p i).layer
    let left:=U.l
    let width:=U.d
    let v:=U.v
    let e:=U.e
    let Anc:=jointWallPhysicalAncestor j
    let Ba:=ancestorPhysical (Anc s) left width
    let Bb:=ancestorPhysical (Anc (s+T.val)) (left+v*T.val) (width+e*T.val)
    let W:=U.V (ancestorExp (-Bb) g)
    let time:=fun r : ℝ=>s+T.val-r
    let X₀:=fun r : ℝ=>left+v*(T.val-r)
    let w:=fun r : ℝ=>width+e*(T.val-r)
    let q:=actualAncestorReverseWeight j s T.val left width v e
    let P:=fun r=>W.agePath (projIcc 0 T.val T.property r)
    let Y:=fun r x=>Real.exp (∑ i,(j i).observe 0 0 x (time r))*((Real.sqrt (w r))⁻¹*jetRep (W.ageCurvature r) ((x-X₀ r)/(w r)))
    let energy:=fun r=>roughCellPair (fun y=>q (r,y)) (P r) (P r)
    let comp:=fun r=>(∫ x,deriv (physicalKSHeightSlope φ hφ (time r)) x*(Y r x)^2)/2
    let V:=A n
    let Δ:=fun r x=>∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 (time r)) x)^2
    let G:=fun r x=>∑ i,(j i).θ/2*((j i).observedGeometry 0 0 (time r) x)
    let G₀:=fun r x=>(j (Fin.last n)).θ/2*((j (Fin.last n)).observedGeometry 0 0 (time r) x)
    let net:=fun r=>comp r-(1/4:ℝ)*(∫ x,(deriv (deriv (Y r)) x)^2)-(∫ x,Δ r x*(Y r x)^2)/8-
      ((∫ x,G r x*(Y r x)^2)-(∫ x,G₀ r x*(Y r x)^2))+
      (4-V^(4/3-α-2*κ)/256+E₀*V^(-2/3-α))*energy r
    1≤V₀ → m≤A n → 0<s → (∀ r∈Icc (0:ℝ) T.val,0<width+e*r) → |v| * T.val≤1 → |v+e| * T.val≤1 →
    (∀ i,(p i).start≤s ∧ s+T.val≤(p i).finish) →
    (∀ i r,r∈Icc (0:ℝ) T.val → ∀ x∈Icc (left+v*r) (left+v*r+(width+e*r)), |x-(p i).center (s+r)|≤3*(p i).width) →
    (∀ r∈Ioo (0:ℝ) T.val,∀ x∈Ioo (X₀ r) (X₀ r+w r),
      (j (Fin.last n)).age*(A n)^(2-κ)/2≤(j (Fin.last n)).bareObservation 0 0 (time r) x) →
    ∀ rate : ℝ→ℝ,IntervalIntegrable rate volume 0 T.val → (∀ᵐ r : ℝ,0≤rate r) →
      (∀ᵐ r ∂volume.restrict (Ioo 0 T.val),net r≤rate r*energy r) →
      ‖ContinuousLinearMap.adjoint (jointWallConjugatedFlow Ba Bb U.S) g‖≤Real.exp (∫ r in 0..T.val,rate r)*‖g‖ := by
  obtain ⟨E₀,m,ep,hm,go⟩:=finite_HL_actual_deep_prefix_form hk hk₁ D1 budget ha hsplit hE h₁ h₃
  refine ⟨E₀,m,ep,hm,?_⟩
  intro φ hφ T M V₀ n A p s U g j left width v e Anc Ba Bb W time X₀ w q P Y energy comp V Δ G G₀ net V1 active sp wide leftSmall rightSmall times strip deep rate ir positive spectral
  have prod : IntervalIntegrable (fun r=>rate r*energy r) volume 0 T.val :=
    finite_HL_true_rate_product j s left width v e W sp (fun t=>wide t t.property) rate ir
  have prefBound:=go V₀ n p s left width v e W V1 active sp wide leftSmall rightSmall times strip deep (fun r=>rate r*energy r) prod spectral
  let R:=fun r=>2*rate r
  have prodR : IntervalIntegrable (fun r=>R r*energy r) volume 0 T.val := by simpa only [R,mul_assoc] using prod.const_mul 2
  have H:=accumulated_rate_gronwall energy R T.property (ir.const_mul 2) prodR
    (positive.mono fun r hr=>mul_nonneg (by norm_num) hr) (by
      intro b hb
      have pay:=prefBound b hb
      change energy b-energy 0≤2*∫ r in 0..b,rate r*energy r at pay
      dsimp only [R]
      simp_rw [mul_assoc]
      rw [intervalIntegral.integral_const_mul]
      linarith only [pay])
  obtain ⟨start,finish⟩:=finite_HL_reverse_canonical_endpoints j U g
  change energy 0=_ at start
  change energy T.val=_ at finish
  rw [start,finish,show (∫ r in 0..T.val,R r)=2*∫ r in 0..T.val,rate r by exact intervalIntegral.integral_const_mul ..] at H
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mp
  rw [mul_pow,sq (Real.exp _),←Real.exp_add]
  simpa only [two_mul,mul_comm (‖g‖^2)] using H
end KS.Stability