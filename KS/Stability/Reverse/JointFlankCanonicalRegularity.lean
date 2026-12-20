import KS.Stability.Reverse.JointFlankReferenceGauge
import KS.Stability.Reverse.JointCanonicalGauge
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- All H² and clamped qualifications used by the pure reference
comparison hold for the same canonical joint-gauge physical column. -/
theorem reverse_joint_flank_canonical_regularity {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (R : ℝ) (hR : 0<R) {K : ℝ} (hK : 0<K) {r₀ r₁ : ℝ}
    (h₀ : 0≤r₀) (h₁ : r₀<r₁) (hP : 0<1-3*r₁^4/20)
    {p dp z : CellL2} (jet : CellZeroTraceJet p dp z)
    (t l w : ℝ) (ht : 0<t) (hw : 0<w)
    (htI : ∀ i,t∈Icc (j i).a (j i).b)
    (buf : ∀ i x,x∈Icc l (l+w) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) :
    let b₀ := fun x => -(Real.log (physicalTwoFlankWeight φ hφ R hR K r₀ r₁ t x))/2
    let G := fun x => (∑ i,(j i).observe 0 0 x t)+b₀ x
    let Y := fun x => Real.exp (G x)*((Real.sqrt w)⁻¹*jetRep z ((x-l)/w))
    ContDiff ℝ 1 Y ∧ (∀ᵐ x ∂volume,DifferentiableAt ℝ (deriv Y) x) ∧
      (∀ a b,AbsolutelyContinuousOnInterval (deriv Y) a b) ∧
      MemLp Y 2 volume ∧ MemLp (deriv Y) 2 volume ∧ MemLp (deriv (deriv Y)) 2 volume ∧
      (∀ x,x≤l ∨ l+w≤x → Y x=0 ∧ deriv Y x=0) := by
  intro b₀ G Y
  obtain ⟨fb,eb,db,sb,k,lk⟩ := reverse_joint_flank_wall_gauge j R hR hK h₀ h₁ hP t l w ht hw htI buf
  obtain ⟨B,A,bv,hB,⟨K',hA⟩,_⟩ := reverse_joint_reference_gauge G _ l w hw fb eb db sb lk
  obtain ⟨D,Z,H⟩ : ∃ D Z,C1ZeroExtension (ancestorExp B p) D Z :=
    ⟨_,_,zero_trace_jet_C1 (ancestor_exp_rough_jet jet B A hB hA)⟩
  let Y' := fun x => (Real.sqrt w)⁻¹*jetRep Z ((x-l)/w)
  have YY : Y'=Y := reverse_joint_canonical_gauge G (zero_trace_jet_C1 jet) B H l w hw bv
  rw [←YY]
  obtain ⟨dy,dz,_,ac,iy,id,iz,eq,_⟩ := reverse_physical_zero_jet H l w hw
  have C : ContDiff ℝ 1 Y' := contDiff_const.mul (H.regular.comp ((contDiff_id.sub contDiff_const).div_const w))
  refine ⟨C,dz,ac,iy,id,iz,?_⟩
  intro x hx
  have out : (x-l)/w≤0 ∨ 1≤(x-l)/w := hx.elim
    (fun h => Or.inl (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hw.le))
    (fun h => Or.inr ((le_div_iff₀ hw).mpr (by linarith)))
  have off := H.outside _ out
  change _ ∧ deriv (fun x => (Real.sqrt w)⁻¹*jetRep Z ((x-l)/w)) x=0
  rw [eq x,off.2,mul_zero]
  dsimp only [Y']
  simp [off.1]

end KS.Stability

