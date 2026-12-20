import KS.Stability.Flanks.ReceiverBadSlice
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
theorem macro_flank_physical_mass {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ)
    (R : ℝ) (hR : 0<R) {K : ℝ} (hK : 0<K) {r₀ r₁ : ℝ}
    (h₀ : 0≤r₀) (h₁ : r₀<r₁) (hP : 0<1-3*r₁^4/20)
    (t l w : ℝ) (ht : 0<t) (hw : 0<w)
    (htI : ∀ i,t∈Icc (j i).a (j i).b)
    (buf : ∀ i x,x∈Icc l (l+w) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)))
    {u du z : CellL2} (jet : CellZeroTraceJet u du z) :
    let q:=physicalTwoFlankWeight φ hφ R hR K r₀ r₁
    let a:=fun x=> -(Real.log (q t x))/2
    let β:=fun x=>(∑ i,(j i).observe 0 0 x t)+a x
    let Y:=fun x=>Real.exp (β x)*((Real.sqrt w)⁻¹*jetRep z ((x-l)/w))
    (∫ x,(Y x)^2)=roughCellPair (fun y=>Real.exp (2*∑ i,(j i).observe 0 0 (l+w*y) t)/q t (l+w*y)) u u := by
  intro q a β Y
  let S:=fun x=>deriv (fun y=>∑ i,(j i).observe 0 0 y t) x+deriv a x
  obtain ⟨fb,eb,db,sb,k',lk⟩:=reverse_joint_flank_wall_gauge j R hR hK h₀ h₁ hP t l w ht hw htI buf
  obtain ⟨b₀,a₀,bv,hB,⟨k₀,hA⟩,_⟩:=reverse_joint_reference_gauge β S l w hw fb eb db sb lk
  obtain ⟨D,Z,H⟩ : ∃ D Z,C1ZeroExtension (ancestorExp b₀ u) D Z :=
    ⟨_,_,zero_trace_jet_C1 (ancestor_exp_rough_jet jet b₀ a₀ hB hA)⟩
  let Y' := fun x : ℝ => (Real.sqrt w)⁻¹*jetRep Z ((x-l)/w)
  have YY : Y'=Y := reverse_joint_canonical_gauge β (zero_trace_jet_C1 jet) b₀ H l w hw bv
  have mass:=reverse_physical_weighted_pair b₀ u D Z H l w hw (fun _=>1)
  simp only [one_mul] at mass
  change (∫ x,(Y' x)^2)=_ at mass
  rw [YY] at mass
  apply mass.trans
  apply integral_congr_ae (μ:=cellMeasure)
  filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with y hy
  rw [bv y (mem_Icc_of_Ioc hy)]
  have pos:=(physicalTwoFlankWeight_bounds φ hφ R hR K h₀ h₁ hP t (l+w*y))
  have pp : 0<q t (l+w*y):=pos.1.trans_le pos.2.1
  dsimp only [β,a]
  rw [show 2*((∑ i,(j i).observe 0 0 (l+w*y) t)+ -(Real.log (q t (l+w*y)))/2)=
    2*(∑ i,(j i).observe 0 0 (l+w*y) t)-Real.log (q t (l+w*y)) by ring,Real.exp_sub,Real.exp_log pp]

end KS.Stability
