import KS.Stability.JointWalls.WeightedNearPair
import KS.Stability.JointWalls.WeightedFarCells
import KS.Stability.JointWalls.StoppedBlock
import KS.Stability.Estimates.SignedMacroFarCells
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
/-- Fixed physical mother and child propagation on the same canonical grid.
Near blocks only require the actual signed shell comparison on the clipped
supports. The far blocks use the adjoint of the very same mother operator. -/
theorem signed_macro_stopped_receiver {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {m n : ℕ} (time : Fin (n+1) → ℝ) (T : Fin n → ℝ≥0) (M : Fin m → ℝ)
    (U : (j : Fin m) → (i : Fin n) → CanonicalWallCell φ hφ (time i.castSucc) (T i) (M j))
    (L D : Fin m → ℝ → ℝ) (mother : Fin m) (Ba Bb : C(ℝ,ℝ)) (base vm ℓ k W gain P K E : ℝ)
    (ord : Monotone time) (hℓ : 0<ℓ) (hk : 0≤k) (hg : 0≤gain) (hP : 0≤P) (hK : 0≤K) (hE : 0≤E) :
    let a := time 0
    let b := time (Fin.last n)
    let S := fun j => wallForwardNodes (fun r => (U j r).S) (Fin.last n)
    let A := fun j => ancestorPhysical Ba (L j a) (D j a)
    let Z := fun j => ancestorPhysical Bb (L j b) (D j b)
    let GN := fun j => jointWallConjugatedFlow (A j) (Z j) (S j)
    let tilt := fun (γ t : ℝ) => (⟨fun y : ℝ => γ*(L mother t+D mother t*y-base-vm*t),by fun_prop⟩ : C(ℝ,ℝ))
    let grid := fun t => motherGridIndices (L mother t) (D mother t) (base+vm*t) ℓ
    let lift := fun j t => wallCoordinateTransfer (L j t) (D j t) (L mother t) (D mother t)
    let fee := fun w => 144*P*K*Real.exp (-(k*w)/16)
    (∀ j t,t∈Icc a b → 0<D j t) → E+gain+Real.log 2≤k*ℓ →
    (∀ γ,γ=k ∨ γ= -k → ∀ g : CellL2,‖ancestorExp (A mother-tilt γ a) ((S mother).adjoint g)‖≤
      Real.exp E*‖ancestorExp (Z mother-tilt γ b) g‖) →
    (∀ i∈grid b,∀ j∈grid a,(i-j).natAbs≤1 → ∃ C : StoppedGridPair φ hφ L D mother a b base vm ℓ k i,
      W≤C.W ∧ ‖GN C.child‖≤Real.exp (-gain) ∧
      let o := base+(i:ℝ)*ℓ+ℓ/2+(vm-C.u)*b
      ∀ x y : CellL2,
        (∀ᵐ z ∂cellMeasure,z∉{z : ℝ | |L C.child a+D C.child a*z-(o+C.u*a)|<C.W} → x z=0) →
        (∀ᵐ z ∂cellMeasure,z∉{z : ℝ | |L C.child b+D C.child b*z-(o+C.u*b)|<C.W/2} → y z=0) →
        let f := ancestorExp (A C.child) x
        let g := ancestorExp (-(Z C.child)) y
        |inner ℝ (S C.child f) g-inner ℝ (S mother (lift C.child a f)) (lift C.child b g)|≤fee C.W*‖x‖*‖y‖) →
    ‖GN mother‖≤9*(Real.exp (-gain)+fee W) := by
  intro a b S A Z GN tilt grid lift fee wide gap signed children
  have ab := ord (Fin.zero_le (Fin.last n))
  have af : a∈Icc a b := ⟨le_rfl,ab⟩
  have bf : b∈Icc a b := ⟨ab,le_rfl⟩
  have f0 : 0≤fee W := by dsimp only [fee];positivity
  apply signed_macro_schur (L mother a) (D mother a) (base+vm*a) (L mother b) (D mother b) (base+vm*b) ℓ
    (wide _ _ af) (wide _ _ bf) hℓ _ (Real.exp (-gain)+fee W) (add_nonneg (Real.exp_pos _).le f0)
  · intro i hi j hj close p ps
    obtain ⟨C,cw,ch,compare⟩ := children i hi j hj close
    apply joint_wall_weighted_near_block _ _ (GN mother) p (Real.exp (-gain)) (fee W) (Real.exp_pos _).le f0
    intro g gs
    obtain ⟨⟨x,lx,nx,sx⟩,⟨y,ly,ny,sy⟩⟩ := joint_wall_grid_lifts (L C.child) (D C.child) (L mother) (D mother)
      a b base vm C.u ℓ C.W i j ab hℓ (zero_lt_one.trans_le C.floor) C.cells C.move close p g ps gs
      (fun t ht => ⟨wide _ _ ht,wide _ _ ht⟩) C.clip
    dsimp only at lx ly
    refine ⟨GN C.child,x,y,ch,nx,ny,?_⟩
    rw [←lx,←ly]
    have nest (t : ℝ) (ht : t∈Icc a b) : Ioc (L C.child t) (L C.child t+D C.child t)⊆Ioc (L mother t) (L mother t+D mother t) := by
      intro z hz
      obtain ⟨h₁,h₂⟩ := C.clip t ht
      exact ⟨lt_of_le_of_lt ((le_max_left ..).trans_eq h₁.symm) hz.1,hz.2.trans (h₂.trans_le (min_le_left ..))⟩
    rw [joint_wall_weighted_near_pair Ba Bb (S C.child) (S mother) _ _ _ _ _ _ _ _ (wide _ _ af) (wide _ _ af) (wide _ _ bf) (wide _ _ bf) (nest a af) (nest b bf) x y]
    apply (compare x y sx sy).trans
    have pay : fee C.W≤fee W := by
      dsimp only [fee]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left cw hk]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pay (norm_nonneg _)) (norm_nonneg _)
  · intro i j far p ps
    have H := signed_macro_far_cells (A mother) (Z mother) (S mother) (L mother)
      (fun t => L mother t+D mother t) a b base vm k ℓ E gain hk (add_nonneg hE hg) gap
    simp only [add_sub_cancel_left] at H
    apply (H signed i j far p ps).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right f0) (by positivity)) (norm_nonneg _)

end KS.Stability