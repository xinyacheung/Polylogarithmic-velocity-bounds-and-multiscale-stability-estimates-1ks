import KS.Stability.PhysicalSpace.NaturalStripRepresentatives
open Set Filter MeasureTheory SchwartzMap LineDeriv
open scoped NNReal ContDiff Topology BoundedContinuousFunction
namespace KS.Stability

/-- Identify the real physical field and all its actual H² jet representatives,
including their reality (needed before using real amplitude caps). -/
theorem reverse_joint_jet_representatives (u : ℝ → ℝ) (U : ℕ → H2) (n : ℕ)
    (base : ∀ x,(u x:ℂ)=2*h2Representative0 (U 0) x)
    (graph : ∀ j<n,h2ToL2 (U (j+1))=h2D1 (U j)) :
    (∀ j≤n,∀ x,((iteratedDeriv j u x:ℝ):ℂ)=2*h2Representative0 (U j) x) ∧
    (∀ x,((iteratedDeriv (n+1) u x:ℝ):ℂ)=2*h2Representative1 (U n) x) ∧ ContDiff ℝ n u := by
  have one (j : ℕ) (h : ∀ x,((iteratedDeriv j u x:ℝ):ℂ)=2*h2Representative0 (U j) x) (x : ℝ) :
      HasDerivAt (iteratedDeriv j u) (2*(h2Representative1 (U j) x).re) x ∧
      ((iteratedDeriv (j+1) u x:ℝ):ℂ)=2*h2Representative1 (U j) x := by
    have d := (hasDerivAt_h2Representative0 (U j) x).const_mul (2:ℂ)
    have re : (fun y => (2*h2Representative0 (U j) y).re)=iteratedDeriv j u := by
      funext y
      simpa only [Complex.ofReal_re] using congrArg Complex.re (h y).symm
    have im : ∀ y,(2*h2Representative0 (U j) y).im=0 := fun y => by
      simpa only [Complex.ofReal_im] using congrArg Complex.im (h y).symm
    have dr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x d
    change HasDerivAt (fun y => (2*h2Representative0 (U j) y).re) _ x at dr
    rw [re] at dr
    have di : (2*h2Representative1 (U j) x).im=0 :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x d).unique
        ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq (Eventually.of_forall im))
    refine ⟨by simpa using dr,?_⟩
    rw [iteratedDeriv_succ,dr.deriv]
    exact Complex.ext rfl (by simpa only [Complex.ofReal_im] using di.symm)
  have J (j : ℕ) (hj : j≤n) : ∀ x,((iteratedDeriv j u x:ℝ):ℂ)=2*h2Representative0 (U j) x := by
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using base
    | succ j ih =>
      have he := h2Representative0_ae (U (j+1))
      rw [graph j (by omega)] at he
      have eq := Measure.eq_of_ae_eq (he.trans (h2Representative1_ae (U j)).symm)
        (h2Representative0 (U (j+1))).continuous (h2Representative1 (U j)).continuous
      intro x
      exact (one j (ih (by omega)) x).2.trans (by rw [←congrFun eq x])
  refine ⟨J,fun x => (one n (J n le_rfl) x).2,?_⟩
  apply (contDiff_iff_iteratedDeriv (n:=(n:ℕ∞))).mpr
  constructor
  · intro j hj
    have eq : iteratedDeriv j u=(fun x => (2*h2Representative0 (U j) x).re) :=
      funext fun x => congrArg Complex.re (J j (by exact_mod_cast hj) x)
    rw [eq]
    exact Complex.continuous_re.comp (continuous_const.mul (h2Representative0 (U j)).continuous)
  · intro j hj x
    exact (one j (J j (by exact_mod_cast (le_of_lt hj))) x).1.differentiableAt

/-- The order-zero input for the representative theorem is the original
KS physical slope, with its exact factor of two. -/
theorem reverse_joint_physical_slope_rep0 (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (a T : ℝ≥0) (ap : 0<a) (at' : a≤T) (s : Icc (a:ℝ) (T:ℝ)) :
    let U := mildH2TrajectoryFrom 0 a T ap (h1D1 φ) (heightSlopeTrajectory T (globalHeightRestriction T (globalHeight φ hφ)))
    ∀ x,(physicalKSHeightSlope φ hφ s x:ℂ)=2*h2Representative0 (U s) x := by
  intro U x
  obtain ⟨_,_,_,J⟩ := physicalKS_natural_strip_representatives φ hφ a T ap at'
  let F := fun y => globalHeightRepresentativeTime φ hφ s y
  have zero (y : ℝ) : (F y).im=0 := by
    have P := congrArg Complex.im (globalHeightRepresentativeTime_star_fixed φ hφ s y)
    change -(F y).im=(F y).im at P
    linarith
  have st : 0<(s:ℝ) := lt_of_lt_of_le ap s.property.1
  have d : HasDerivAt F (iteratedDeriv 1 F x) x := by
    rw [iteratedDeriv_one]
    exact (((globalHeightRepresentativeTime_spatial_and_timePDE φ hφ s st).1.differentiable (by decide)) x).hasDerivAt
  have di : (iteratedDeriv 1 F x).im=0 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x d).unique
    ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq (Eventually.of_forall zero))
  have p := (J s x).1
  change iteratedDeriv 1 F x=h2Representative0 (U s) x at p
  change ((2*(iteratedDeriv 1 F x).re:ℝ):ℂ)=_
  rw [←p]
  have di' : (deriv F x).im=0 := by simpa only [iteratedDeriv_one] using di
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,di']

end KS.Stability

