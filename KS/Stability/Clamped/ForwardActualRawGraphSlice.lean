import KS.Stability.JointWalls.PhysicalJetPayment
import KS.Stability.Reverse.ActualCellWeight
import KS.Stability.Clamped.ForwardProtectedPressure
import KS.Stability.Clamped.ForwardRawCell
import KS.Stability.Clamped.ForwardSpatialExtension
import KS.Stability.Clamped.ForwardRawGraphBudget
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

set_option maxHeartbeats 1500000 in
/-- The actual forward physical slice with the inverse ancestor weight.
The (k^4) upper bound is for the raw shell graph only. -/
theorem actual_forward_protected_raw_graph_slice {a g : ℝ} (ha : 0<a) (hg : 0<g ∧ g<1)
    (E₀ : ℝ) (hE₀ : 0≤E₀) :
    ∃ Γ m : ℝ,0≤Γ ∧ 1<m ∧ ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) {p dp z : CellL2}
      (_H : CellZeroTraceJet p dp z) (t l w k : ℝ),
      let V := scaleAmplitude V₀ g n
      0<t → 0<w → 1≤V₀ → m≤V → 1≤k → k^3=2*V →
      (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+a))) →
      (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) →
      (∀ i,t∈Icc (j i).a (j i).b) →
      (∀ i x,x∈Icc l (l+w) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) →
      (∀ i,1≤(j i).age) → (∀ x∈Ioo l (l+w),∃ p₀,ProtectedActualFootPast φ hφ p₀ t x V) →
      (∀ x∈Ioo l (l+w),∀ i,
        let z := x-(j i).speed*(t-(j i).epoch)
        |physicalKSHeightLinearTerm φ hφ t ((j i).finiteLeft t z+(j i).speed*(t-(j i).epoch))|≤E₀ ∧
        |physicalKSHeightLinearTerm φ hφ t ((j i).finiteRight t z+(j i).speed*(t-(j i).epoch))|≤E₀) →
      let b := fun x => -(∑ i,(j i).observe 0 0 x t)
      let S := fun x => -(deriv (fun ξ => ∑ i,(j i).observe 0 0 ξ t) x)
      let q := fun y => Real.exp (2*b (l+w*y))
      let Y := fun x => Real.exp (b x)*((Real.sqrt w)⁻¹*jetRep z ((x-l)/w))
      2*((∫ x, -(deriv (deriv Y) x+(S x)^2*Y x)^2+
          (2*(S x*deriv Y x)+deriv S x*Y x)^2+(deriv Y x)^2-(S x*Y x)^2)+
        (∫ x,physicalFiniteSignedWeakPressure j 0 0 (t,x)*(Y x)^2))+
        (k^4*roughCellPair q p p+w⁻¹^2*roughCellPair q dp dp+
          w⁻¹^4*roughCellPair q z z)/16 ≤ (Γ*k^4)*roughCellPair q p p := by
  obtain ⟨C,m,hC,hm,Press⟩ := actual_forward_protected_signed_pressure ha hg
  obtain ⟨C',m',hC',hm',Pay⟩ := joint_wall_physical_jet_payment ha hg
  refine ⟨2*(C+E₀+2*C'+5),max m m',by linarith only [hE₀,hC,hC'],hm.trans_le (le_max_left ..),?_⟩
  intro V₀ n φ hφ j p dp z H t l w k V ht hw h0 hV hk amp θ cap times buf ages past feet b S q Y
  have pm : m≤V := (le_max_left ..).trans hV
  have cm : m'≤V := (le_max_right ..).trans hV
  obtain ⟨Bpos,Apos,val,dd,K,lip⟩ := reverse_actual_cell_weight j t l w ht hw times buf
  obtain ⟨β,_,_,bb,k₀,L⟩ := actual_finite_ancestor_common_extension j 0 0 t l (l+w)
    ht (lt_add_of_pos_right _ hw) times buf
  let B := -Bpos
  let A := -Apos
  have der (y : ℝ) : HasDerivAt B (A y) y := (dd y).neg
  have la : LipschitzWith K A := lip.neg
  have bv (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : B y=b (l+w*y) := by
    change -Bpos y=-(∑ i,(j i).observe 0 0 (l+w*y) t)
    rw [val y hy]
  let e := ancestorExpC B
  let hD := (ancestor_exp_rough_qualification B A der la).2.2
  let Z := cellMulC e z+(2:ℝ) • cellMulC (e*A) dp+weakDerivProduct (e*A) hD p
  let Y' := fun x => (Real.sqrt w)⁻¹*jetRep Z ((x-l)/w)
  have J := zero_trace_jet_C1 (ancestor_exp_rough_jet H B A der la)
  have yeq : Y'=Y := actual_forward_canonical_weighted_field b (zero_trace_jet_C1 H) B J l w hw bv
  have ineq := reverse_physical_zero_jet J l w hw
  obtain ⟨_,_,_,_,NY,_,_,_,_⟩ := ineq
  change MemLp Y' 2 volume at NY
  rw [yeq] at NY
  have out (x : ℝ) (hx : x∉Ioo l (l+w)) : Y x=0 := by
    have d : (x-l)/w≤0 ∨ 1≤(x-l)/w := by
      by_cases h : x≤l
      · exact Or.inl (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hw.le)
      · exact Or.inr ((le_div_iff₀ hw).mpr (by
          have R := le_of_not_gt (fun R => hx ⟨lt_of_not_ge h,R⟩); linarith))
    rw [←yeq]
    change (Real.sqrt w)⁻¹*jetRep Z ((x-l)/w)=0
    rw [(J.outside _ d).1,mul_zero]
  let S₀ := fun x => -deriv β x
  have hs : EqOn S₀ S (Ioo l (l+w)) := fun x hx => congrArg Neg.neg (bb (mem_Icc_of_Ioo hx))
  have C₁ := actual_forward_physical_coercivity_local_slope J l w hw S S₀ L.neg hs
  change (∫ x, -(deriv (deriv Y') x+(S x)^2*Y' x)^2+
          (2*(S x*deriv Y' x)+deriv S x*Y' x)^2+(deriv Y' x)^2-(S x*Y' x)^2) ≤ _ at C₁
  change (∫ x, -(deriv (deriv Y') x+(S x)^2*Y' x)^2+
          (2*(S x*deriv Y' x)+deriv S x*Y' x)^2+(deriv Y' x)^2-(S x*Y' x)^2) ≤
    -(5/16:ℝ)*(∫ x,(deriv (deriv Y') x)^2)+
      513*(∫ x,(S x^2*Y' x)^2)+34*(∫ x,(deriv S x*Y' x)^2)+4*(∫ x,(Y' x)^2) at C₁
  rw [yeq] at C₁
  have ms := reverse_physical_weighted_pair B p _ Z J l w hw (fun _ => 1)
  simp only [one_mul] at ms
  change (∫ x,(Y' x)^2)=_ at ms
  rw [yeq] at ms
  have mass : (∫ x,(Y x)^2)=roughCellPair q p p := by
    apply ms.trans
    apply integral_congr_ae (μ := cellMeasure)
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with y hy
    change Real.exp (2*B y)*(p y*p y)=Real.exp (2*b (l+w*y))*(p y*p y)
    rw [bv y (mem_Icc_of_Ioc hy)]
  let G := fun x => ∑ i,(j i).θ/2*((j i).observedGeometry 0 0 t x)
  let D := fun x => ∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
  let N := roughCellPair q p p
  have NP : 0≤N := by
    change 0≤roughCellPair q p p
    rw [←mass]
    exact integral_nonneg (fun _ => sq_nonneg _)
  have dp0 : 0≤∫ x,(deriv (deriv Y) x)^2 := integral_nonneg (fun _ => sq_nonneg _)
  have pre := scaleAmplitude_prefix_ge h0 hg pm
  have wt (i : Fin (n+1)) : 0≤(j i).θ := by
    rw [θ]; exact Real.rpow_nonneg ((zero_lt_one.trans hm).le.trans (pre i.val (Nat.le_of_lt_succ i.isLt))) _
  have mat0 : 0≤∫ x,D x*(Y x)^2 :=
    integral_nonneg (fun _ => mul_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (wt i) (sq_nonneg _))) (sq_nonneg _))
  have gp : 0≤∫ x,G x*(Y x)^2 := by
    apply integral_nonneg
    intro x
    apply mul_nonneg _ (sq_nonneg _)
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (div_nonneg (wt i) (by norm_num))
    unfold PhysicalFiniteHeightLayer.observedGeometry finiteClippedEnvelopeGeometry
    exact div_nonneg (mul_nonneg (Real.sSup_nonneg' ⟨0,Or.inl rfl,le_rfl⟩)
      (Real.sSup_nonneg' ⟨0,Or.inl rfl,le_rfl⟩)) (by positivity)
  have pay := Pay V₀ n φ hφ j t l w 0 Y ht hw h0 cm θ cap times buf ages past NY out
  have vc : 0<V := (zero_lt_one.trans hm).trans_le pm
  have big : V^(4/3:ℝ)≤k^4 := by
    have raw := Real.rpow_le_rpow vc.le (show V≤k^3 by linarith only [amp,vc])
      (by norm_num : (0:ℝ)≤4/3)
    rw [←Real.rpow_natCast_mul (zero_le_one.trans hk),show (3:ℕ)*(4/3:ℝ)=4 by norm_num] at raw
    exact raw.trans_eq (Real.rpow_natCast k 4)
  have physical : (∫ x,physicalFiniteSignedWeakPressure j 0 0 (t,x)*(Y x)^2)≤
      -(∫ x,D x*(Y x)^2)/4-(∫ x,G x*(Y x)^2)+(C+E₀)*(k^4*N) := by
    simpa only [D,G,mass,N] using Press V₀ n φ hφ j t l w E₀ k Y ht hw h0 pm hk amp hE₀ θ cap times past feet NY out
  let J₀ := 513*(∫ x,(S x^2*Y x)^2)+34*(∫ x,(deriv S x*Y x)^2)
  have material : J₀≤(∫ x,D x*(Y x)^2)/8+C'*(k^4*N) := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left big (zero_le_one.trans hC')) NP
    simp only [zero_pow (by decide : 4≠0),mul_zero,add_zero] at pay
    have flip : (fun x => (deriv S x*Y x)^2) =
        fun x => (deriv (deriv (fun y => ∑ i,(j i).observe 0 0 y t)) x*Y x)^2 := by
      funext x
      dsimp only [S]
      rw [deriv.fun_neg,neg_mul,neg_sq]
    have flip₂ : (fun x => (S x^2*Y x)^2) = fun x =>
        ((deriv (fun y => ∑ i,(j i).observe 0 0 y t) x)^2*Y x)^2 := by
      funext x
      simp only [S,neg_sq]
    unfold J₀
    rw [flip,flip₂]
    rw [mass] at pay
    have h' : (C'*V^(4/3:ℝ))*N≤C'*(k^4*N) := h.trans_eq (by ring)
    exact pay.trans (add_le_add le_rfl h')
  have raw := actual_forward_raw_cell j H t l w ht hw times buf
  change w⁻¹^2*roughCellPair q dp dp+w⁻¹^4*roughCellPair q z z≤
    6*(∫ x,(deriv (deriv Y) x)^2)+9*(∫ x,(Y x)^2)+4*J₀ at raw
  rw [mass] at raw C₁
  let spatial : ℝ := ∫ x, -(deriv (deriv Y) x+(S x)^2*Y x)^2+
          (2*(S x*deriv Y x)+deriv S x*Y x)^2+(deriv Y x)^2-(S x*Y x)^2
  have C₁' : spatial≤(-5/16:ℝ)*(∫ x,(deriv (deriv Y) x)^2)+J₀+4*N := by
    convert C₁ using 1
    dsimp only [J₀,N]
    ring
  have H := actual_forward_raw_graph_budget spatial _ N (∫ x,(deriv (deriv Y) x)^2) (∫ x,D x*(Y x)^2)
    (∫ x,G x*(Y x)^2) J₀ _ k C' (C+E₀) NP dp0 mat0 gp hk (zero_le_one.trans hC')
    C₁' physical material raw
  dsimp only [N,spatial] at H
  convert H using 1
  ring
end KS.Stability
