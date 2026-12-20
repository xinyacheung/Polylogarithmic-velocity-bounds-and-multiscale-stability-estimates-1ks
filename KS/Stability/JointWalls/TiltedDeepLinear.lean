import KS.Stability.Reverse.PhysicalZeroJet
import KS.Stability.JointWalls.TiltedZeroJet
import KS.Stability.Estimates.StoppedDeepLinearPayment
import KS.Stability.Estimates.WeakTestDensityLimit

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- On one true slice, discharge the constant-in-space linear term in the
physical conjugated jet. Its mass is exactly the original exp(2B) cell energy. -/
theorem joint_wall_tilted_deep_linear_slice {a g κ : ℝ} (ha : 0<a)
    (hg : 0<g ∧ g<1) (hκ : 2*κ<a) (hE : 0<4/3-a-2*κ) :
    ∃ m : ℝ,1<m ∧ ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) {p dp z : CellL2}
      (_H : CellZeroTraceJet p dp z) (t l w o u β : ℝ),
      let V := scaleAmplitude V₀ g n
      let q := fun y : ℝ => Real.exp (2*((∑ i,(j i).observe 0 0 (l+w*y) t)+β*(l+w*y-(o+u*t))))
      0<t → 0<w → 1≤V₀ → m≤V → (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+a))) →
      (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) →
      (∀ i,t∈Icc (j i).a (j i).b) →
      (∀ i x,x∈Icc l (l+w) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) →
      (∀ᵐ x ∂volume,x∈Ioo l (l+w) → ∃ k,ProtectedActualFootPast φ hφ k t x V) →
      ∃ (B : C(ℝ,ℝ)) (D Z : CellL2),
        (∀ y∈Icc (0:ℝ) 1,B y=(∑ i,(j i).observe 0 0 (l+w*y) t)+β*(l+w*y-(o+u*t))) ∧
        C1ZeroExtension (ancestorExp B p) D Z ∧
        let Y := fun x : ℝ => (Real.sqrt w)⁻¹*jetRep Z ((x-l)/w)
        (∫ x,(Y x)^2)=roughCellPair q p p ∧
        -((∑ i,(j i).θ)/2)*(∫ x,physicalKSHeightLinearTerm φ hφ t x*(Y x)^2)≤
          (∫ x,(deriv (deriv Y) x)^2)/16+(V^(4/3-a-2*κ)/256)*roughCellPair q p p := by
  obtain ⟨m,hm,Pay⟩ := stopped_deep_linear_payment ha hg hκ hE
  refine ⟨m,hm,?_⟩
  intro V₀ n φ hφ j p dp z H t l w o u β V q ht hw h0 hV wθ cap htI buf past
  obtain ⟨B,hB,D,Z,HZ⟩ := joint_wall_tilted_zero_jet j H t l w o u β ht hw htI buf
  refine ⟨B,D,Z,hB,HZ,?_⟩
  intro Y
  obtain ⟨dy,d₂,ac,ac₁,N,N₁,N₂,first,_⟩ := reverse_physical_zero_jet HZ l w hw
  have out (x : ℝ) (hx : x∉Ioo l (l+w)) : (x-l)/w≤0 ∨ 1≤(x-l)/w := by
    by_cases h : x≤l
    · exact Or.inl (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hw.le)
    · apply Or.inr
      apply (le_div_iff₀ hw).mpr
      have := le_of_not_gt (fun h' => hx ⟨lt_of_not_ge h,h'⟩)
      linarith
  have py : ∀ᵐ x ∂volume,(Y x≠0 ∨ deriv Y x≠0) → ∃ k,ProtectedActualFootPast φ hφ k t x V := by
    filter_upwards [past] with x hp
    intro hy
    apply hp
    by_contra hn
    obtain ⟨hp0,hd0⟩ := HZ.outside _ (out x hn)
    exact hy.elim (fun h => h (by dsimp only [Y]; rw [hp0,mul_zero]))
      (fun h => h (by rw [first x,hd0,mul_zero]))
  have ywall : Y=wallExtendFun l w (jetRep Z) := by
    funext x
    by_cases h : x∈Ioc l (l+w)
    · simp [wallExtendFun,h,Y]
    · have h' : x∉Ioo l (l+w) := fun k => h ⟨k.1,k.2.le⟩
      simp [wallExtendFun,h,Y,(HZ.outside _ (out x h')).1]
  have mass : (∫ x,(Y x)^2)=roughCellPair q p p := by
    rw [ywall,wall_extend_sq l w hw,intervalIntegral.integral_of_le zero_le_one]
    apply integral_congr_ae (μ := cellMeasure)
    have hmem : ∀ᵐ y ∂cellMeasure,y∈Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    filter_upwards [HZ.valueRep,cell_mulC_ae (ancestorExpC B) p,hmem] with y A E hy
    change (ancestorExp B p) y=jetRep Z y at A
    rw [←A]
    unfold ancestorExp
    rw [E]
    change (Real.exp (B y)*p y)^2=Real.exp (2*((∑ i,(j i).observe 0 0 (l+w*y) t)+β*(l+w*y-(o+u*t))))*(p y*p y)
    rw [←hB y ⟨hy.1.le,hy.2⟩,two_mul,Real.exp_add]
    ring
  refine ⟨mass,?_⟩
  rw [←mass]
  exact Pay V₀ n φ hφ j t Y ht h0 hV wθ cap py dy d₂ ac ac₁ N N₁ N₂
end KS.Stability
