import KS.Stability.Reverse.JointLocalLocatedShockHistory
import KS.Stability.FiniteIntervals.HLPhysicalShortAge
open Set SchwartzMap
open scoped NNReal
namespace KS.Stability

/-- A terminal true depth produces a located strong past shock path,
with explicit time and space radii obtained from the one parent cap. -/
theorem reverse_joint_local_physical_shock_history :
    ∃ C : ℝ,1≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (p epoch : ℝ) {a b u v x r h D : ℝ}, a≤b → u≤v → 0<h → 0<r → r^2≤1 → 0<D →
      0<a-4*r^4 →
      let M := (r^3)⁻¹
      let H := physicalKSGalileanHeight φ hφ p epoch
      let R := D/(8*M)
      (∀ t∈Icc (a-4*r^4) b,∀ y∈Icc (u-8*r) (v+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch t y|≤M) →
      Icc (x-R) (x+R)⊆Icc (u+4*h*M) (v-4*h*M) →
      b-a≤D/(8*C*M^2) →
      D≤H b x-twoFootEnvelopeIn (H b) h u v x →
      (∀ t∈Icc a b,∀ y∈Icc u v,∀ z∈Icc u v,|H t y-H t z|≤M*|y-z|) ∧
      (∃ K : ℝ≥0,∀ y∈Icc u v,LipschitzOnWith K (fun t => H t y) (Icc a b)) ∧
      ∃ Z : ℝ→ℝ,(∃ J : ℝ≥0,LipschitzOnWith J Z (Icc a b)) ∧
        ∀ t∈Icc a b,|Z t-x|≤h*M ∧ ∃ l∈Icc u v,∃ f∈Icc u v,l<x-R ∧ x+R<f ∧
          (∀ y∈Icc u v,shallowForesightAction (H t) h (Z t) l≤shallowForesightAction (H t) h (Z t) y) ∧
          ∀ y∈Icc u v,shallowForesightAction (H t) h (Z t) f≤shallowForesightAction (H t) h (Z t) y := by
  obtain ⟨J,hJ,HJ⟩ := physicalKS_galilean_rectangle_jets_of_protected_amplitude
  let C := 2*J+1
  have C1 : 1≤C := by dsimp only [C]; linarith only [hJ]
  refine ⟨C,C1,?_⟩
  intro φ hφ p epoch a b u v x r h D hab uv hp hr hr₁ Dp hpast M H R cap room time depth
  have ha : 0<a := hpast.trans_le (sub_le_self _ (by positivity))
  have jets (t : ℝ) (ht : t∈Icc a b) (y : ℝ) (hy : y∈Icc u v) :
      |physicalKSGalileanVelocity φ hφ p epoch t y|≤M ∧
      |deriv (physicalKSHeightSlope φ hφ t) (y+p*(t-epoch))|≤J/r^4 ∧
      |iteratedDeriv 3 (physicalKSHeightSlope φ hφ t) (y+p*(t-epoch))|≤J/r^6 := by
    refine ⟨cap t ⟨by linarith only [ht.1,pow_nonneg hr.le 4],ht.2⟩ y
      ⟨by linarith only [hy.1,hr.le],by linarith only [hy.2,hr.le]⟩,?_⟩
    have j := HJ φ hφ p epoch hr hr₁ hpast cap t ht y hy
    exact ⟨by simpa only [iteratedDeriv_one] using j 1 (by decide), j 3 (by decide)⟩
  obtain ⟨hS,hT⟩ := physicalKS_galilean_height_rectangle_bounds φ hφ p epoch ha jets
  have Mp : 0<M := by dsimp only [M]; positivity
  have Cp := zero_lt_one.trans_le C1
  have rp : 0<R := div_pos Dp (by positivity)
  have bound : J/r^4+J/r^6+M^2/2≤C*M^2 := by
    dsimp only [C,M]; field_simp [hr.ne']
    nlinarith only [mul_le_mul_of_nonneg_left hr₁ (zero_le_one.trans hJ)]
  let K : ℝ≥0 := ⟨C*M^2,mul_nonneg Cp.le (sq_nonneg _)⟩
  have tl (x : ℝ) (hx : x∈Icc u v) : LipschitzOnWith K (fun t => H t x) (Icc a b) := by
    apply LipschitzOnWith.of_dist_le_mul; intro t ht s hs
    exact (hT t ht s hs x hx).trans (mul_le_mul_of_nonneg_right bound (abs_nonneg _))
  refine ⟨hS,⟨K,tl⟩,?_⟩
  apply reverse_joint_local_located_shock_history uv hab hp Mp rp Dp room K hS tl depth
  have cl := (le_div_iff₀ (show 0<8*C*M^2 by positivity)).mp time
  have rad : R*(8*M)=D := by dsimp only [R]; field_simp
  change 2*(C*M^2)*(b-a)+2*M*R≤D/2
  nlinarith only [cl,rad]

end KS.Stability


