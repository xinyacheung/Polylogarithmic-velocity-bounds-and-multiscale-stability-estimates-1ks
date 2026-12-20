import KS.Stability.Clamped.ForwardPhysicalSpatialSquares
import KS.Stability.Clamped.ForwardMaterialFlux
import KS.Stability.Clamped.ForwardCanonicalField
import KS.Stability.Reverse.ActualCellWeight
import KS.Stability.Reverse.ActualCellSlopeJets
import KS.Stability.Reverse.PhysicalFormIntegrable
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
set_option maxHeartbeats 1500000 in
theorem actual_forward_physical_slice_generator
    {T : ℝ≥0} (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s : ℝ) (hs : 0<s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (v e M : ℝ) (g : CellL2) (W : ClampedEvolution φ hφ s l d v e M g)
    (b c : C(TimeInterval T,CellCoeffs))
    (hc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y= -(v+e*y.val-physicalKSHeightSlope φ hφ (s+t.val) (l t+d t*y.val))/d t ∧
      c t y=deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y.val)-e/(2*d t)) :
    ∀ᵐ r ∂timeMeasure T,
      let u := projIcc 0 T.val T.property r
      let f := u
      let t := s+f.val
      let left := l f
      let w := d f
      let X := fun y : ℝ => left+w*y
      let U := physicalKSHeightSlope φ hφ t
      let β := fun y : ℝ => (v+e*y-U (X y))/w
      let p := W.path u
      let z := W.curvature r
      let dp := cellVolterra z
      let F := globalOperatorForce (explicitCurvatureTimeGenerator d hd b c) W.curvature
      ∀ (n : ℕ) (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (q qt : ℝ → ℝ),
      (∀ i,t∈Icc (j i).a (j i).b) →
      (∀ i x,x∈Icc left (left+w) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) →
      EqOn q (fun y => Real.exp (2*(-(∑ i,(j i).observe 0 0 (X y) t)))) (Ioo 0 1) →
      MemLp qt (⊤ : ENNReal) cellMeasure →
      (∀ᵐ y ∂cellMeasure,qt y/2-β y*deriv q y/2+q y*deriv U (X y)/2=
        q y*physicalFiniteSignedWeakPressure j 0 0 (t,X y)) →
      let S := fun x => -(deriv (fun ξ => ∑ i,(j i).observe 0 0 ξ t) x)
      let Y := fun x => Real.exp (-(∑ i,(j i).observe 0 0 x t))*((Real.sqrt w)⁻¹*jetRep z ((x-left)/w))
      roughCellPair qt p p/2+(roughCellPair q (F r) z+2*roughCellPair (deriv q) (F r) dp+
        roughCellPair (deriv (deriv q)) (F r) p) =
      (∫ x, -(deriv (deriv Y) x+(S x)^2*Y x)^2+(2*(S x*deriv Y x)+deriv S x*Y x)^2+
        (deriv Y x)^2-(S x*Y x)^2)+(∫ x,physicalFiniteSignedWeakPressure j 0 0 (t,x)*(Y x)^2) := by
  filter_upwards [actual_forward_physical_spatial_squares φ hφ s hs l d hd v e M g W b c hc,
    clamped_curvature_zero_trace_jet W] with r gen jet
  intro u f t left w X U β p z dp F n j q qt ts buf eq ht mat S Y
  have t₀ : 0<t := add_pos_of_pos_of_nonneg hs f.property.1
  obtain ⟨Bpos,Apos,bvpos,derpos,K,lippos⟩ := reverse_actual_cell_weight j t left w t₀ (hd f) ts buf
  let B := -Bpos
  let A := -Apos
  have der (y : ℝ) : HasDerivAt B (A y) y := (derpos y).neg
  have lip : LipschitzWith K A := lippos.neg
  have bv (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : B y=-(∑ i,(j i).observe 0 0 (left+w*y) t) := by
    change -Bpos y=-(∑ i,(j i).observe 0 0 (left+w*y) t)
    rw [bvpos y hy]
  have slotspos := reverse_actual_cell_slope_jets j t left w t₀ (hd f) ts buf Bpos Apos derpos bvpos
  have slots : ∀ᵐ y ∂cellMeasure,A y=w*S (left+w*y) ∧ deriv (A:ℝ → ℝ) y=w^2*deriv S (left+w*y) := by
    filter_upwards [slotspos] with y H
    change -Apos y=w*(-deriv (fun ξ => ∑ i,(j i).observe 0 0 ξ t) (left+w*y)) ∧
      deriv (fun z => -Apos z) y=w^2*deriv (fun ξ => -deriv (fun ζ => ∑ i,(j i).observe 0 0 ζ t) ξ) (left+w*y)
    rw [deriv.fun_neg,deriv.fun_neg,H.1,H.2]
    simp [mul_neg]
  let hB := der
  let hA := lip
  let B₂ := B+B
  let A₂ := A+A
  have bv₂ (x : ℝ) : B₂ x=2*B x := (two_mul _).symm
  have av₂ (x : ℝ) : A₂ x=2*A x := (two_mul _).symm
  have hB₂ (x : ℝ) : HasDerivAt B₂ (A₂ x) x := (hB x).add (hB x)
  have hA₂ : LipschitzWith (K+K) A₂ := hA.add hA
  have eq₂ : EqOn q (fun y => Real.exp (B₂ y)) (Ioo 0 1) := by
    intro x hx
    change q x=Real.exp (B₂ x)
    rw [bv₂,bv x (mem_Icc_of_Ioo hx)]
    exact eq hx
  have bound := gen B A hB K hA B₂ A₂ hB₂ _ hA₂ bv₂ av₂ q eq₂ S slots
  let E := ancestorExpC B
  let hD := (ancestor_exp_rough_qualification B A hB hA).2.2
  let P := ancestorExp B p
  let D := cellMulC E dp+cellMulC (E*A) p
  let Z := cellMulC E z+(2:ℝ) • cellMulC (E*A) dp+weakDerivProduct (E*A) hD p
  have H := zero_trace_jet_C1 (ancestor_exp_rough_jet jet B A hB hA)
  change C1ZeroExtension P D Z at H
  let Y' := fun x : ℝ => (Real.sqrt w)⁻¹*jetRep Z ((x-left)/w)
  have YY : Y'=Y := actual_forward_canonical_weighted_field
    (fun x => -(∑ i,(j i).observe 0 0 x t)) (zero_trace_jet_C1 jet) B H left w (hd f) bv
  have E₂ (y : ℝ) : HasDerivAt (fun z => Real.exp (2*B z)) ((ancestorExpC B₂*A₂) y) y := by
    change HasDerivAt (fun z => Real.exp (2*B z)) (Real.exp (B₂ y)*A₂ y) y
    simpa only [bv₂] using (hB₂ y).exp
  have mat' := actual_forward_material_flux j B H t left w v e t₀ (hd f) q qt (ancestorExpC B₂*A₂)
    ht (fun y hy => (eq₂ hy).trans (congrArg Real.exp (bv₂ y))) E₂ mat
  let qD := ancestorExpC B₂*A₂
  let R := roughCellPair (fun y => -β y*qD y/2+deriv U (X y)/2*ancestorExpC B₂ y) p p
  let L₄' := fun x => (deriv (deriv Y') x+(S x)^2*Y' x)^2-(2*S x*deriv Y' x+deriv S x*Y' x)^2
  let L₂' := fun x => (deriv Y' x)^2-(S x*Y' x)^2
  let P' := ∫ x,physicalFiniteSignedWeakPressure j 0 0 (t,x)*(Y' x)^2
  change roughCellPair q (F r) z+2*roughCellPair (deriv q) (F r) dp+
    roughCellPair (deriv (deriv q)) (F r) p=-(∫ x,L₄' x)+(∫ x,L₂' x)+R at bound
  have K : (fun y => -β y*qD y/2+deriv U (X y)/2*Real.exp (2*B y)) =
      (fun y => -β y*qD y/2+deriv U (X y)/2*ancestorExpC B₂ y) := by
    funext y
    change -β y*qD y/2+deriv U (X y)/2*Real.exp (2*B y)=
      -β y*qD y/2+deriv U (X y)/2*Real.exp (B₂ y)
    rw [bv₂ y]
  change roughCellPair qt p p/2+roughCellPair
    (fun y => -β y*qD y/2+deriv U (X y)/2*Real.exp (2*B y)) p p=P' at mat'
  rw [K] at mat'
  change roughCellPair qt p p/2+R=P' at mat'
  have combine : roughCellPair qt p p/2+(roughCellPair q (F r) z+
     2*roughCellPair (deriv q) (F r) dp+roughCellPair (deriv (deriv q)) (F r) p)=
     -(∫ x,L₄' x)+(∫ x,L₂' x)+P' := by
    rw [bound]
    linarith only [mat']
  apply combine.trans
  let L₄ := fun x => (deriv (deriv Y) x+(S x)^2*Y x)^2-(2*S x*deriv Y x+deriv S x*Y x)^2
  let L₂ := fun x => (deriv Y x)^2-(S x*Y x)^2
  change -(∫ x,(deriv (deriv Y') x+(S x)^2*Y' x)^2-(2*S x*deriv Y' x+deriv S x*Y' x)^2)+
    (∫ x,(deriv Y' x)^2-(S x*Y' x)^2)+(∫ x,physicalFiniteSignedWeakPressure j 0 0 (t,x)*(Y' x)^2) = _
  rw [YY]
  obtain ⟨b,_,_,bb,k,L⟩ := actual_finite_ancestor_common_extension j 0 0 t left (left+w) t₀
    (lt_add_of_pos_right _ (hd f)) ts buf
  let shifted := fun x => -deriv b x
  have Kshift : LipschitzWith k shifted := L.neg
  have I := reverse_physical_form_integrable H left w (hd f) shifted S Kshift
    (fun x hx => congrArg Neg.neg (bb (mem_Icc_of_Ioo hx)))
  change Integrable (fun x => (deriv (deriv Y') x+(S x)^2*Y' x)^2-(2*S x*deriv Y' x+deriv S x*Y' x)^2) ∧
    Integrable (fun x => (deriv Y' x)^2-(S x*Y' x)^2) at I
  rw [YY] at I
  change -(∫ x,L₄ x)+(∫ x,L₂ x)+_=_+_
  have I₄ : Integrable (fun x => -L₄ x) := I.1.neg
  have I₂ : Integrable L₂ := I.2
  rw [←integral_neg,←integral_add I₄ I₂]
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  dsimp only [L₄,L₂]
  ring
end KS.Stability
