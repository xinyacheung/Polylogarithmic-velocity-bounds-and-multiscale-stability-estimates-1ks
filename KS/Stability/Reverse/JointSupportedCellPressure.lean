import KS.Stability.Reverse.JointFractionalLinearPayment
import KS.Stability.JointWalls.TrueFootCharge
open Set MeasureTheory SchwartzMap
open scoped ENNReal NNReal
namespace KS.Stability

/-- The receiving-pressure term and both true feet on an actual supported
cell use the same local mass and the specified part of its curvature. -/
theorem reverse_joint_supported_cell_pressure {a g κ σ : ℝ} (ha : 0<a) (hg : 0<g ∧ g<1)
    (hκ : 2*κ<a) (hE : 0<4/3-a-2*κ) (sp : 0<σ) (s₁ : σ≤1) :
    ∃ m : ℝ,1<m ∧ ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ) (t l w v z E : ℝ) (Y : ℝ → ℝ),
      let V := scaleAmplitude V₀ g n
      let Θ := ∑ i,(j i).θ
      let e := physicalKSHeightLinearTerm φ hφ t
      let F := fun x => ∑ i,(j i).θ/2*(j i).observedFootError 0 0 (t,x)
      0<t → v≤z → 1≤V₀ → m≤V → 0≤E →
      (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+a))) →
      (∀ i,((j i).L:ℝ)≤scaleAmplitude V₀ g i.val) →
      (∀ x,x∉Ioo l (l+w) → Y x=0) → tsupport Y⊆Icc v z →
      (∀ᵐ x ∂volume,(Y x≠0 ∨ deriv Y x≠0) → ∃ p,ProtectedActualFootPast φ hφ p t x V) →
      (∀ x∈Ioo l (l+w),∀ i,
        let off := x-(j i).speed*(t-(j i).epoch)
        |e ((j i).finiteLeft t off+(j i).speed*(t-(j i).epoch))|≤E ∧
        |e ((j i).finiteRight t off+(j i).speed*(t-(j i).epoch))|≤E) →
      Differentiable ℝ Y → (∀ᵐ x ∂volume,DifferentiableAt ℝ (deriv Y) x) →
      (∀ u v,AbsolutelyContinuousOnInterval Y u v) → (∀ u v,AbsolutelyContinuousOnInterval (deriv Y) u v) →
      MemLp Y 2 volume → MemLp (deriv Y) 2 volume → MemLp (deriv (deriv Y)) 2 volume →
      IntervalIntegrable (fun x => F x*(Y x)^2) volume v z ∧
      -(Θ/2)*(∫ x in v..z,e x*(Y x)^2)+(∫ x in v..z,F x*(Y x)^2)≤
        (σ/16)*(∫ x in v..z,(deriv (deriv Y) x)^2)+(V^(4/3-a-2*κ)/256+E*V^(-2/3-a))*(∫ x in v..z,(Y x)^2) := by
  obtain ⟨m,hm,P⟩ := reverse_joint_fractional_linear_payment ha hg hκ hE sp s₁
  obtain ⟨m',_,A⟩ := joint_wall_true_foot_charge ha hg
  refine ⟨max m m',hm.trans_le (le_max_left _ _),?_⟩
  intro V₀ n φ hφ j t l w v z E Y V Θ e F ht vz h0 hV ep θ cap off supp past feet dy d₂ ac ac' i₀ i₁ i₂
  have H := P V₀ n φ hφ j t Y ht h0 ((le_max_left _ _).trans hV) θ cap past dy d₂ ac ac' i₀ i₁ i₂
  obtain ⟨fi,fc⟩ := A V₀ n φ hφ j t l w E Y i₀ off h0 ((le_max_right _ _).trans hV) ep θ cap feet
  have loc (f : ℝ → ℝ) (h : ∀ x,x∉Icc v z → f x=0) : (∫ x in v..z,f x)=∫ x,f x := by
    rw [intervalIntegral.integral_of_le vz,←integral_Icc_eq_integral_Ioc]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero h
  have yo (x : ℝ) (hx : x∉Icc v z) : Y x=0 := image_eq_zero_of_notMem_tsupport (fun h => hx (supp h))
  have zo (x : ℝ) (hx : x∉Icc v z) : deriv (deriv Y) x=0 := deriv_of_notMem_tsupport (fun h => hx (supp (tsupport_deriv_subset h)))
  refine ⟨fi.intervalIntegrable,?_⟩
  rw [loc _ (fun x hx => by simp [yo x hx]),loc _ (fun x hx => by simp [yo x hx]),loc _ (fun x hx => by simp [zo x hx]),loc _ (fun x hx => by simp [yo x hx])]
  change -(Θ/2)*(∫ x,e x*(Y x)^2)≤(σ/16)*(∫ x,(deriv (deriv Y) x)^2)+(V^(4/3-a-2*κ)/256)*(∫ x,(Y x)^2) at H
  change (∫ x,F x*(Y x)^2)≤(E*V^(-2/3-a))*(∫ x,(Y x)^2) at fc
  linarith only [H,fc]
end KS.Stability
