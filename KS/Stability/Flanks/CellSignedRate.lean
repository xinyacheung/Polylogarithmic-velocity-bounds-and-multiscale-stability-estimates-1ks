import KS.Stability.Flanks.PhysicalDensity
import KS.Stability.Flanks.SignedTrace
import KS.Stability.DeepWings.ActualSignedDissipativeRate
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The clamped energy of the true two-flank gauge pays any signed
relative majorant of its exact space-integrated physical density. -/
theorem macro_flank_cell_signed_rate {κ d α : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤d) (budget : 4+κ<d*(κ/2000)) {n : ℕ} {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s M : ℝ} {f : CellL2} {A : ℕ→ℝ} (p : (i : Fin (n+1))→HLProtectedReceiver φ hφ (A i.val) d α)
    (left width v e : ℝ)
    (W : ReverseClampedEvolution φ hφ s (affineWall T left v) (affineWall T width e) v e M f)
    (R : ℝ) (hR : 0<R) (K : ℝ) (kp : 0<K)
    (amp : ∀ i : Fin (n+1),1≤A i.val) (sp : 0<s) (wide : ∀ r∈Icc (0:ℝ) T.val,0<width+e*r)
    (leftSmall : |v| * T.val≤1) (rightSmall : |v+e| * T.val≤1)
    (times : ∀ i,(p i).start≤s ∧ s+T.val≤(p i).finish)
    (strip : ∀ i r,r∈Icc (0:ℝ) T.val → ∀ x∈Icc (left+v*r) (left+v*r+(width+e*r)),|x-(p i).center (s+r)|≤3*(p i).width)
    (rate diss : ℝ→ℝ) (ir : IntervalIntegrable rate volume 0 T.val)
    (iD : IntervalIntegrable diss volume 0 T.val) :
    let j:=fun i=>(p i).layer
    let F:=macroFlankCellForms j left width v e W R hR K
    let energy:=fun r=>(F r).1
    let primitive:=fun t=>∫ r in (0:ℝ)..t,rate r
    (∀ᵐ r ∂volume.restrict (Ioo 0 T.val),(F r).2+diss r≤rate r*energy r) →
    Real.exp (-primitive T.val)*energy T.val+(∫ r in 0..T.val,Real.exp (-primitive r)*diss r)≤energy 0 := by
  intro j F energy primitive over
  apply macro_flank_signed_rate_trace j s left width v e W sp (fun t=>wide t t.property) R hR K kp rate diss ir iD
  intro a b a0 ab bT
  obtain ⟨iS,exactS⟩:=macro_flank_physical_density hk hk₁ D1 budget p left width v e W R hR K kp
    amp sp wide leftSmall rightSmall times strip a b a0 ab bT
  have sub : uIcc a b⊆uIcc (0:ℝ) T.val := by
    rw [uIcc_of_le ab.le,uIcc_of_le T.property]
    exact Icc_subset_Icc a0.le bT.le
  have aeSub : Ioc a b⊆Ioo (0:ℝ) T.val := fun _ hz=>⟨a0.trans hz.1,hz.2.trans_lt bT⟩
  have loc:=signed_rate_energy_with_dissipation energy (fun r=>(F r).2) rate diss ab.le iS (ir.mono_set sub)
    (iD.mono_set sub) exactS (ae_mono (Measure.restrict_mono_set (μ:=volume) aeSub) over)
  let localP := fun t=>∫ r in a..t,rate r
  let factor := Real.exp (-primitive a)
  have f (t : ℝ) (ht : t∈uIcc a b) :
      Real.exp (-primitive t)=factor*Real.exp (-localP t) := by
    rw [uIcc_of_le ab.le] at ht
    have Ia := ir.mono_set (show uIcc (0:ℝ) a⊆uIcc 0 T.val by
      rw [uIcc_of_le a0.le,uIcc_of_le T.property]
      exact Icc_subset_Icc_right (ab.le.trans bT.le))
    have Ib := ir.mono_set (show uIcc a t⊆uIcc 0 T.val by
      rw [uIcc_of_le ht.1,uIcc_of_le T.property]
      exact Icc_subset_Icc a0.le (ht.2.trans bT.le))
    have Aeq := intervalIntegral.integral_add_adjacent_intervals Ia Ib
    dsimp only [factor,primitive,localP]
    rw [←Real.exp_add]
    congr 1
    linarith only [Aeq]
  have pay := mul_le_mul_of_nonneg_left loc (show 0≤factor from Real.exp_nonneg _)
  change factor*(Real.exp (-localP b)*energy b+(∫ r in a..b,Real.exp (-localP r)*diss r))≤factor*energy a at pay
  have eqI : (∫ r in a..b,Real.exp (-primitive r)*diss r)=
      factor*(∫ r in a..b,Real.exp (-localP r)*diss r) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    change Real.exp (-primitive x)*diss x=factor*(Real.exp (-localP x)*diss x)
    rw [f x hx]
    ring
  change Real.exp (-primitive b)*energy b-Real.exp (-primitive a)*energy a≤
    -(∫ r in a..b,Real.exp (-primitive r)*diss r)
  rw [eqI,f b right_mem_uIcc]
  dsimp only [factor] at pay ⊢
  linarith only [pay]


end KS.Stability
