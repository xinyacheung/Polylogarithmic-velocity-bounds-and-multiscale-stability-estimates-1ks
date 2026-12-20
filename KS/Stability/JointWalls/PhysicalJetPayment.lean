import KS.Stability.JointWalls.ProtectedShellCoefficient
import KS.Stability.Reverse.IntegratedDeepCost
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The spatial-jet debit on any genuine test supported in the same actual
protected interval. In particular it applies unchanged to the field picked
by the canonical forward/backward operator. -/
theorem joint_wall_physical_jet_payment {a g : ℝ} (ha : 0<a) (hg : 0<g ∧ g<1) :
    ∃ C m : ℝ,1≤C ∧ 1<m ∧ ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) (t l w β : ℝ) (Y : ℝ → ℝ),
      let V := scaleAmplitude V₀ g n
      0<t → 0<w → 1≤V₀ → m≤V → (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+a))) →
      (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) →
      (∀ i,t∈Icc (j i).a (j i).b) →
      (∀ i x,x∈Icc l (l+w) → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
        Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) →
      (∀ i,1≤(j i).age) → (∀ x∈Ioo l (l+w),∃ p₀,ProtectedActualFootPast φ hφ p₀ t x V) →
      MemLp Y 2 volume → (∀ x,x∉Ioo l (l+w) → Y x=0) →
      let S := fun x => deriv (fun ξ => ∑ i,(j i).observe 0 0 ξ t) x+β
      let Δ := fun x => ∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
      513*(∫ x,(S x^2*Y x)^2)+34*(∫ x,(deriv S x*Y x)^2)≤
        (∫ x,Δ x*(Y x)^2)/8+(C*V^(4/3:ℝ)+4104*β^4)*(∫ x,(Y x)^2) := by
  obtain ⟨C,m,hC,hm,Cap⟩ := joint_wall_protected_shell_coefficient ha hg
  refine ⟨C,m,hC,hm,?_⟩
  intro V₀ n φ hφ j t l w β Y V ht hw h0 hV wθ cap times buf ages past NY off S Δ
  have B := (Cap V₀ n φ hφ j t l w β ht hw h0 hV wθ cap times buf ages past).2
  let c := C*V^(4/3:ℝ)+4104*β^4
  have pay : ∀ᵐ x ∂volume,(513*S x^4+34*(deriv S x)^2+0)*(Y x)^2≤(Δ x/8+c)*(Y x)^2 := by
    filter_upwards [B] with x H
    by_cases wall : x∈Ioo l (l+w)
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      change 513*S x^4+34*(deriv S x)^2+0≤Δ x/8+(C*V^(4/3:ℝ)+4104*β^4)
      simpa only [add_zero,add_assoc] using H wall
    · simp [off x wall]
  obtain ⟨_,_,iD⟩ := reverse_material_slice_integrable j t (Fin.last n) times Y NY
  have H := reverse_integrate_deep_cost (A:=S) (D:=Δ) (G₀:=fun _ => c) ((measurable_deriv _).add measurable_const) NY iD
    (hG:=NY.integrable_sq.const_mul c) (k:=0) le_rfl pay
  simpa only [zero_mul,add_zero,integral_const_mul,c] using H
end KS.Stability