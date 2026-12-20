import KS.Stability.Reverse.JointIMSOneSided
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem reverse_joint_ims_physical_one_sided {ι : Type*} (I : Finset ι) (c d h : ι → ℝ → ℝ)
    (cd : ∀ i∈I,∀ y,HasDerivAt (c i) (d i y) y) (dh : ∀ i∈I,∀ y,HasDerivAt (d i) (h i y) y)
    (C A q Y : ℝ → ℝ) (l w s₂ s₄ : ℝ) (dy : Differentiable ℝ Y) (dz : ∀ᵐ x ∂volume,DifferentiableAt ℝ (deriv Y) x)
    (off : ∀ x,x∉Icc l (l+w) → Y x=0)
    (norm : ∀ x∈Ioo l (l+w),∑ i∈I,(c i x)^2=1)
    (cap : ∀ x∈Ioo l (l+w),(∑ i∈I,(d i x)^2)≤s₂ ∧ (∑ i∈I,(h i x)^2)≤s₄) :
    let V := fun i y => c i y*Y y
    let D := deriv Y
    let Z := deriv D
    let F := fun i x => jointSpatialDensity (C x) (A x) (q x) (V i x) (deriv (V i) x) (deriv (deriv (V i)) x)
    let L := fun x => jointSpatialDensity (C x) (A x) (q x) (Y x) (D x) (Z x)
    ∀ᵐ x ∂volume,L x≤(∑ i∈I,F i x)+8*s₂*(D x)^2+2*s₄*(Y x)^2+2*s₂*|Z x*Y x| ∧
        (Z x)^2≤2*(∑ i∈I,(deriv (deriv (V i)) x)^2)+2*s₂^2*(Y x)^2 := by
  intro V D Z F L
  filter_upwards [dz,(volume:Measure ℝ).ae_ne l,(volume:Measure ℝ).ae_ne (l+w)] with x dzx xl xr
  by_cases hx : x∈Ioo l (l+w)
  · have one : (fun y => ∑ i∈I,(c i y)^2) =ᶠ[𝓝 x] fun _ => 1 :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) (fun y hy => norm y hy)
    obtain ⟨eq₁,eq₂⟩ := reverse_joint_ims_cutoffs I c d h x cd dh one
    have H := reverse_joint_ims_one_sided I (fun i => c i x) (fun i => d i x) (fun i => h i x)
      (norm x hx) eq₁ eq₂ (C x) (A x) (q x) (Y x) (D x) (Z x)
    let p₂ := ∑ i∈I,(d i x)^2
    let p₄ := ∑ i∈I,(h i x)^2
    have f (i) (hi : i∈I) : deriv (V i)=fun y => c i y*D y+d i y*Y y := by
      funext y
      have E := ((cd i hi y).mul (dy y).hasDerivAt).deriv
      change deriv (V i) y=_ at E
      rw [E];dsimp only [D];ring
    have g (i) (hi : i∈I) : deriv (deriv (V i)) x=c i x*Z x+2*d i x*D x+h i x*Y x := by
      rw [f i hi]
      change deriv (c i*deriv Y+d i*Y) x=_
      rw [(((cd i hi x).mul dzx.hasDerivAt).add ((dh i hi x).mul (dy x).hasDerivAt)).deriv]
      dsimp only [Z,D];ring
    have row : (∑ i∈I,F i x)=∑ i∈I,jointSpatialDensity (C x) (A x) (q x) (c i x*Y x)
        (c i x*D x+d i x*Y x) (c i x*Z x+2*d i x*D x+h i x*Y x) := by
      apply Finset.sum_congr rfl;intro i hi;dsimp only [F];rw [g i hi,f i hi]
    have cur : (∑ i∈I,(deriv (deriv (V i)) x)^2)=∑ i∈I,(c i x*Z x+2*d i x*D x+h i x*Y x)^2 := by
      apply Finset.sum_congr rfl;intro i hi;rw [g i hi]
    have pp : 0≤p₂ := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    obtain ⟨pa,pb⟩ := cap x hx
    change p₂≤s₂ at pa
    change p₄≤s₄ at pb
    rw [row,cur]
    constructor
    · apply H.1.trans
      linarith only [mul_le_mul_of_nonneg_right pa (sq_nonneg (D x)),mul_le_mul_of_nonneg_right pb (sq_nonneg (Y x)),mul_le_mul_of_nonneg_right pa (abs_nonneg (Z x*Y x))]
    · apply H.2.trans
      linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pp pa 2) (sq_nonneg (Y x))]
  · have nt : x∉Icc l (l+w) := fun h => hx ⟨lt_of_le_of_ne h.1 xl.symm,lt_of_le_of_ne h.2 xr⟩
    have ns (f : ℝ → ℝ) (out : ∀ y,y∉Icc l (l+w) → f y=0) : x∉tsupport f :=
      fun h => nt (closure_minimal (fun y hy => by by_contra ht;exact hy (out y ht)) isClosed_Icc h)
    have zeros (f : ℝ → ℝ) (out : ∀ y,y∉Icc l (l+w) → f y=0) :
        f x=0 ∧ deriv f x=0 ∧ deriv (deriv f) x=0 :=
      ⟨out x nt,deriv_of_notMem_tsupport (ns f out),deriv_of_notMem_tsupport (fun h => ns f out (tsupport_deriv_subset h))⟩
    obtain ⟨v₀,v₁,v₂⟩ := zeros Y off
    have vi (i : ι) := zeros (V i) (fun y out => by dsimp only [V];rw [off y out,mul_zero])
    have fi (i : ι) : F i x=0 := by simp [F,jointSpatialDensity,(vi i).1,(vi i).2.1,(vi i).2.2]
    have zi (i : ι) : (deriv (deriv (V i)) x)^2=0 := by rw [(vi i).2.2];norm_num
    simp [L,F,D,Z,jointSpatialDensity,v₀,v₁,v₂,(vi _).1,(vi _).2.1,(vi _).2.2]
end KS.Stability


