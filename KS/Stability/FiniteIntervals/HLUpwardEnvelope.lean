import KS.Stability.FiniteIntervals.HLCommonBirthComparison
open Set Filter MeasureTheory
open scoped NNReal Topology
namespace KS.Stability
/-- The least possible uniform error of an antitone approximation is at
most half the largest upward excursion. A one-sided cone construction
preserves the original local Lipschitz bound and defines a global test. -/
theorem finite_HL_upward_envelope (U : ℝ→ℝ) {a z δ : ℝ} {K : NNReal} (az : a≤z)
    (u : ContinuousOn U (Icc a z)) (lip : LipschitzOnWith K U (Icc a z))
    (rise : ∀ x∈Icc a z,∀ y∈Icc a z,x≤y → U y-U x≤δ) :
    ∃ S : ℝ→ℝ,Antitone S ∧ LipschitzWith K S ∧ ∀ x∈Icc a z, |U x-S x|≤δ/2 := by
  let f:=fun x y : ℝ=>U y+(K:ℝ)*max (y-x) 0
  have minExists (x : ℝ) : ∃ q∈Icc a z,IsMinOn (f x) (Icc a z) q := by
    apply isCompact_Icc.exists_isMinOn ⟨a,le_rfl,az⟩
    have C : Continuous (fun y : ℝ=>(K:ℝ)*max (y-x) 0) := by fun_prop
    exact u.add C.continuousOn
  choose m hm best using minExists
  let S:=fun x=>f x (m x)+δ/2
  have hd : 0≤δ:=by simpa only [sub_self] using rise a ⟨le_rfl,az⟩ a ⟨le_rfl,az⟩ le_rfl
  have one (x y : ℝ) : S x-S y≤(K:ℝ)*|x-y| := by
    have H:=best x (hm y)
    have D:=abs_max_sub_max_le_abs (m y-x) (m y-y) 0
    rw [show (m y-x)-(m y-y)=-(x-y) by ring,abs_neg] at D
    have bound:=mul_le_mul_of_nonneg_left ((le_abs_self _).trans D) K.property
    change f x (m x)≤f x (m y) at H
    calc
      S x-S y ≤ (f x (m y)+δ/2)-S y := sub_le_sub_right (add_le_add_left H _) _
      _ = (K:ℝ)*(max (m y-x) 0-max (m y-y) 0) := by dsimp only [S,f];ring
      _ ≤ _ := bound
  refine ⟨S,?_,?_,?_⟩
  · intro x y le
    have bestY:=best y (hm x)
    have mono:=mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_left le (m x)) (le_refl (0:ℝ))) K.property
    change f y (m y)≤f y (m x) at bestY
    exact add_le_add_left (bestY.trans (add_le_add (le_refl (U (m x))) mono)) (δ/2)
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq,abs_le]
    have H:=one y x
    rw [abs_sub_comm y x] at H
    exact ⟨by linarith only [H],one x y⟩
  · intro x hx
    have lo:=best x hx
    change f x (m x)≤f x x at lo
    simp only [f,sub_self,max_self,mul_zero,add_zero] at lo
    have hi : U x≤f x (m x)+δ := by
      rcases le_total (m x) x with lt|lt
      · have R:=rise (m x) (hm x) x hx lt
        dsimp only [f]
        rw [max_eq_right (sub_nonpos.mpr lt),mul_zero,add_zero]
        linarith only [R]
      · have R:=lip.dist_le_mul x hx (m x) (hm x)
        simp only [Real.dist_eq] at R
        rw [abs_of_nonpos (sub_nonpos.mpr lt)] at R
        have small:=(le_abs_self (U x-U (m x))).trans R
        dsimp only [f]
        rw [max_eq_left (sub_nonneg.mpr lt)]
        linarith only [small,hd]
    dsimp only [S,f] at hi ⊢
    exact abs_le.mpr ⟨by linarith only [lo],by linarith only [hi]⟩
end KS.Stability