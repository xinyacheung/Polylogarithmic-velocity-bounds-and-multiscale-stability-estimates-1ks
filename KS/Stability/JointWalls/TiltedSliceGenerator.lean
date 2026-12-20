import KS.Stability.JointWalls.PhysicalGenerator
import KS.Stability.JointWalls.TiltedCellWeight
import KS.Stability.JointWalls.TiltedCanonicalField
import KS.Stability.JointWalls.TiltedSlopeJets
import KS.Stability.Reverse.PhysicalFormIntegrable
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem joint_wall_tilted_slice_generator
    {T : ℝ≥0} (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s : ℝ) (hs : 0<s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0<d t)
    (v e M : ℝ) (g : CellL2) (W : ReverseClampedEvolution φ hφ s l d v e M g)
    (b c : C(TimeInterval T,CellCoeffs))
    (hc : ∀ t : TimeInterval T,∀ y : Icc (0:ℝ) 1,
      b t y=(v+e*y.val-physicalKSHeightSlope φ hφ (s+(timeReverse T t).val)
        (l (timeReverse T t)+d (timeReverse T t)*y.val))/d (timeReverse T t) ∧
      c t y=e/(2*d (timeReverse T t))) :
    ∀ᵐ r ∂timeMeasure T,
      let u := projIcc 0 T.val T.property r
      let f := timeReverse T u
      let t := s+f.val
      let left := l f
      let w := d f
      let X := fun y : ℝ => left+w*y
      let U := physicalKSHeightSlope φ hφ t
      let β := fun y : ℝ => (v+e*y-U (X y))/w
      let p := W.agePath u
      let z := W.ageCurvature r
      let dp := cellVolterra z
      let F := globalOperatorForce (explicitCurvatureTimeGenerator (d.comp (timeReverse T))
        (fun t => hd (timeReverse T t)) b c) W.ageCurvature
      ∀ (n : ℕ) (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (o obs tilt : ℝ) (q qt price : ℝ → ℝ),
      (∀ i,t∈Icc (j i).a (j i).b) →
      (∀ i x,x∈Icc left (left+w) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) →
      EqOn q (fun y => Real.exp (2*((∑ i,(j i).observe 0 0 (X y) t)+tilt*(X y-(o+obs*t))))) (Ioo 0 1) →
      MemLp qt ∞ cellMeasure →
      (∀ᵐ y ∂cellMeasure,qt y/2+β y*deriv q y/2+q y*deriv U (X y)/2=
        q y*price (X y)) →
      let S := fun x => deriv (fun ξ => ∑ i,(j i).observe 0 0 ξ t) x+tilt
      let Y := fun x => Real.exp ((∑ i,(j i).observe 0 0 x t)+tilt*(x-(o+obs*t)))*((Real.sqrt w)⁻¹*jetRep z ((x-left)/w))
      roughCellPair qt p p/2+(roughCellPair q (F r) z+2*roughCellPair (deriv q) (F r) dp+
        roughCellPair (deriv (deriv q)) (F r) p) =
      (∫ x, -(deriv (deriv Y) x+(S x)^2*Y x)^2+(2*(S x*deriv Y x)+deriv S x*Y x)^2+
        (deriv Y x)^2-(S x*Y x)^2)+(∫ x,price x*(Y x)^2) := by
  filter_upwards [joint_wall_physical_generator φ hφ s hs l d hd v e M g W b c hc,
    W.toCurvaturePath.zero_trace_jet] with r gen jet
  intro u f t left w X U β p z dp F n j o obs tilt q qt price ts buf eq ht mat S Y
  have t₀ : 0<t := add_pos_of_pos_of_nonneg hs f.property.1
  obtain ⟨B,A,bv,hB,K,hA⟩ := joint_wall_tilted_cell_weight j t left w o obs tilt t₀ (hd f) ts buf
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
  have jets := joint_wall_tilted_cell_slope_jets j t left w o obs tilt t₀ (hd f) ts buf B A hB bv
  have bound := gen B A hB K hA B₂ A₂ hB₂ _ hA₂ bv₂ av₂ q eq₂ S jets price qt ht mat
  let E := ancestorExpC B
  let hD := (ancestor_exp_rough_qualification B A hB hA).2.2
  let P := ancestorExp B p
  let D := cellMulC E dp+cellMulC (E*A) p
  let Z := cellMulC E z+(2:ℝ) • cellMulC (E*A) dp+weakDerivProduct (E*A) hD p
  have H := zero_trace_jet_C1 (ancestor_exp_rough_jet jet B A hB hA)
  change C1ZeroExtension P D Z at H
  let Y' := fun x : ℝ => (Real.sqrt w)⁻¹*jetRep Z ((x-left)/w)
  have YY : Y'=Y := joint_wall_tilted_canonical_field j (zero_trace_jet_C1 jet) B H t left w o obs tilt (hd f) bv
  let L₄ := fun x => (deriv (deriv Y) x+(S x)^2*Y x)^2-(2*S x*deriv Y x+deriv S x*Y x)^2
  let L₂ := fun x => (deriv Y x)^2-(S x*Y x)^2
  change _= -(∫ x,(deriv (deriv Y') x+(S x)^2*Y' x)^2-(2*S x*deriv Y' x+deriv S x*Y' x)^2)+
    (∫ x,(deriv Y' x)^2-(S x*Y' x)^2)+(∫ x,price x*(Y' x)^2) at bound
  rw [YY] at bound
  apply bound.trans
  obtain ⟨b,_,_,bb,k,L⟩ := actual_finite_ancestor_common_extension j 0 0 t left (left+w) t₀
    (lt_add_of_pos_right _ (hd f)) ts buf
  let shifted := fun x => deriv b x+tilt
  have Kshift : LipschitzWith k shifted := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [shifted,Real.dist_eq,add_sub_add_right_eq_sub] using L.dist_le_mul x y
  have I := reverse_physical_form_integrable H left w (hd f) shifted S Kshift
    (fun x hx => congrArg (fun z => z+tilt) (bb (mem_Icc_of_Ioo hx)))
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
