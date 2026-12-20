import KS.Stability.JointWalls.RootSingleKernel
import KS.Stability.JointWalls.RootResidualSquare
import KS.Stability.JointWalls.RootMollifierExit
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
private theorem root_sqrt_add (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
    Real.sqrt (x+y)≤Real.sqrt x+Real.sqrt y := by
  apply Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),?_⟩
  nlinarith only [Real.sq_sqrt hx,Real.sq_sqrt hy,mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]
set_option maxHeartbeats 400000 in
/-- Uniform finite clamped root estimates imply the true whole-line
linearized KS estimate. The two approximation constants disappear in the
order R→∞, then ε→0; the finite root constant K is unchanged. -/
theorem IsPhysicalLinearizedHeight.root_finite_to_line (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0<s) (P₀ : H1) (P : C(TimeInterval T,H1)) (hP : IsPhysicalLinearizedHeight φ hφ s T P₀ P)
    (δ H : ℝ≥0) (hδ : 0<δ) (endt : δ+H≤T) (K : ℝ) (hK : 0≤K) :
    let a := (s:ℝ)+(δ:ℝ)
    let t0 : TimeInterval T := ⟨δ,δ.property,(le_add_of_nonneg_right H.property).trans endt⟩
    let t1 : TimeInterval T := ⟨(δ:ℝ)+H,add_nonneg δ.property H.property,endt⟩
    (∀ᶠ n : ℕ in atTop,let R:=(n:ℝ)+1;∀ g : CellL2,∃ (M : ℝ) (W : ReverseClampedEvolution φ hφ a
      (affineWall H (-3*R) 0) (affineWall H (6*R) 0) 0 0 M g),‖W.agePath (terminalTime H)‖≤K*‖g‖) →
    ‖h1ToL2 (P t1)‖≤K*‖h1ToL2 (P t0)‖ := by
  intro a t0 t1 root
  let R := fun n : ℕ=>(n:ℝ)+1
  let ε := fun n=>(R n)⁻¹
  have ep (n : ℕ) : 0<ε n := by dsimp [ε,R];positivity
  let ρ := fun n=>physicalLinearizedHeightMollifier (ε n) (ep n)
  have spec (n : ℕ) := physicalLinearizedHeightMollifier_spec (ε n) (ep n)
  let V := fun i=>linearizedHeightRegularizedValue φ hφ s T P₀ P (centeredLinearizedHeightKernel (ρ i))
  let v := fun i (t : TimeInterval T) => (⟨V i ((s:ℝ)+t.val),(hP.regularizedValue_contDiff_four φ hφ s T P₀ P (ρ i) (spec i).1 t).continuous⟩ : C(ℝ,ℝ))
  let small := fun (t : TimeInterval T) (i j : ℕ)=>Real.sqrt (6*R j)*‖jointWallRootTest (R j) (v i t)‖
  let mass := fun (t : TimeInterval T) (i : ℕ)=>Real.sqrt (∫ x,(v i t x)^2)
  have finite (t : TimeInterval T) (i : ℕ) : Tendsto (small t i) atTop (𝓝 (mass t i)) := by
    obtain ⟨_,_,I⟩ := hP.regularized_jet_sq_integral φ hφ s T P₀ P (ρ i) (spec i).1 (spec i).2.1 0
    have Iv : Integrable (fun x=>(v i t x)^2) volume := by simpa only [v,V,ContinuousMap.coe_mk,iteratedDeriv_zero] using (I t).1
    exact joint_wall_root_box_endpoint (v i t) Iv _ (fun j=>joint_wall_root_test_ae (R j) (v i t))
  have unmoll (t : TimeInterval T) : Tendsto (mass t) atTop (𝓝 ‖h1ToL2 (P t)‖) := hP.root_mollifier_exit φ hφ s T hs P₀ P t
  have start : 0<a := add_pos_of_pos_of_nonneg hs δ.property
  obtain ⟨L,hL,hU⟩ := physicalKSHeightSlope_uniform_bound φ hφ start (le_add_of_nonneg_right H.property)
  let k := 1+L
  have hk : 1≤k := le_add_of_nonneg_right hL
  have Lk : L≤k^3 := by dsimp [k];nlinarith only [hL,sq_nonneg L,mul_nonneg hL (sq_nonneg L)]
  let factor := Real.sqrt (H.val*Real.exp (129*k^4*H.val))
  obtain ⟨B,hB,source⟩ := hP.root_residual_square φ hφ s T hs P₀ P t0 t1 hδ (le_add_of_nonneg_right H.property)
  have stop : (s:ℝ)+t1.val=a+H.val := (add_assoc s.val δ.val H.val).symm
  have one (i : ℕ) := source (ρ i) (ε i) (spec i).1 (spec i).2.1 (spec i).2.2.1 (spec i).2.2.2.1 (spec i).2.2.2.2
  choose D Dpos rest using fun i=>one i
  choose E intE Eeq cost using rest
  apply joint_wall_root_iterated_limit (small t0) (small t1) (mass t0) (mass t1) _ _ K (Real.sqrt B*factor) (fun i=>Real.sqrt (D i)*factor)
    (finite t0) (finite t1) (unmoll t0) (unmoll t1)
  intro i
  filter_upwards [root] with j receiver
  have hr : 1≤R j := by dsimp only [R];linarith only [Nat.cast_nonneg (α:=ℝ) j]
  have rp : 0<R j := zero_lt_one.trans_le hr
  let Z := E i (R j) hr
  have iz := intE i (R j) hr
  have actual := Eeq i (R j) hr
  have price := cost i (R j) hr
  dsimp only at iz actual price
  rw [stop] at iz actual price
  have kernel := hP.root_single_kernel φ hφ s T hs P₀ P (ρ i) (spec i).1 (spec i).2.1 δ H hδ endt (R j) rp 0 k K hk hK
  have slope (t : TimeInterval H) (y : Icc (0:ℝ) 1) : |physicalKSHeightSlope φ hφ (a+t.val) (-3*R j+6*R j*y.val)-0|≤k^3 := by
    rw [sub_zero]
    exact (hU _ ⟨le_add_of_nonneg_right t.property.1,add_le_add (le_refl a) t.property.2⟩ _).trans Lk
  have H := kernel slope (receiver _) Z iz actual
  have err1 := (Real.sqrt_le_sqrt price).trans (root_sqrt_add _ _ (div_nonneg (Dpos i) (sq_nonneg _)) (mul_nonneg hB (sq_nonneg _)))
  rw [Real.sqrt_div (Dpos i),Real.sqrt_sq rp.le,Real.sqrt_mul hB,Real.sqrt_sq (ep i).le] at err1
  have err := mul_le_mul_of_nonneg_right err1 (show 0≤factor from Real.sqrt_nonneg _)
  apply H.trans
  change K*(small t0 i j)+Real.sqrt _*factor≤_
  dsimp only [R,ε] at err ⊢
  linarith only [err,show (Real.sqrt (D i)/((j:ℝ)+1)+Real.sqrt B*((i:ℝ)+1)⁻¹)*factor =
    (Real.sqrt (D i)*factor)*((j:ℝ)+1)⁻¹+(Real.sqrt B*factor)*((i:ℝ)+1)⁻¹ by ring]
end KS.Stability