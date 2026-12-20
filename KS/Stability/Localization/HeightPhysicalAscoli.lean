import KS.Stability.Localization.HeightPhysicalModulus
import KS.Stability.Localization.HeightAscoli
open Set MeasureTheory SchwartzMap Filter
open scoped BoundedContinuousFunction Topology
namespace KS.Stability
/-- Uniform compactness of the actual physical potential, using only
one gauge constant per solution on the whole receiver rectangle. -/
theorem local_height_physical_ascoli (φ : ℕ → H1) (realφ : ∀ n,star (h1ToL2 (φ n))=h1ToL2 (φ n))
    (p epoch x₀ r L : ℕ → ℝ) (a b M : ℝ) (ab : a≤b) (hM : 0≤M)
    (lp : ∀ n,0<L n) (pos : ∀ n t,t∈Icc a b → 0<epoch n+(r n)^4*(L n*t))
    (nv : ∀ n,|((L n)^3)⁻¹|≤1) (et : ∀ n,|(r n)^2/L n|≤1) :
    let U := fun n => finiteProtectedHLSlowVelocity (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    let H := fun n => finiteProtectedHLSlowHeight (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    let Z := Icc a b × Icc (-(1/2):ℝ) (1/2)
    (∀ n t,t∈Icc a b → (∫ y in (-1:ℝ)..1,(U n t y)^2)≤M) →
    ∃ (F : Z →ᵇ ℝ) (sub : ℕ→ℕ),StrictMono sub ∧
      TendstoUniformly (fun n (z : Z) => H (sub n) z.1.val z.2.val-H (sub n) a 0) F atTop := by
  intro U H Z mass
  let o : Z := (⟨a,le_rfl,ab⟩,⟨0,by norm_num,by norm_num⟩)
  let v := fun n (z : Z) => H n z.1.val z.2.val-H n a 0
  apply local_height_ascoli o v (Real.sqrt M) (max (b-a) 1) (Real.sqrt_nonneg _)
  · intro z
    apply max_le
    · change |z.1.val-a|≤_
      rw [abs_of_nonneg (sub_nonneg.mpr z.1.property.1)]
      exact (sub_le_sub_right z.1.property.2 a).trans (le_max_left ..)
    · change |z.2.val-0|≤_
      rw [sub_zero]; apply le_trans _ (le_max_right _ _)
      exact abs_le.mpr ⟨by linarith only [z.2.property.1],by linarith only [z.2.property.2]⟩
  · intro n; exact sub_self _
  · intro ε ep
    let f := fun s : ℝ => 2*Real.sqrt (2*s)*Real.sqrt M
    have cf : Continuous f := by dsimp [f]; fun_prop
    obtain ⟨δ,pd,C⟩ := Metric.continuousAt_iff.mp (cf.continuousAt (x:=0)) ε ep
    let s := min (δ/2) (1/8)
    have sp : 0<s := lt_min (by linarith) (by norm_num)
    have ss : 2*s<1/2 := by have a' : s≤1/8 := min_le_right _ _; linarith
    have sd : s<δ := (min_le_left _ _).trans_lt (by linarith)
    have tol := C (x:=s) (by simpa only [Real.dist_eq,sub_zero,abs_of_pos sp] using sd)
    simp only [f,Real.dist_eq,mul_zero,Real.sqrt_zero,zero_mul,sub_zero] at tol
    obtain ⟨D,hd,rule⟩ := local_height_physical_modulus s sp ss
    let K := 3*D*(2+M)
    have kp : 0≤K := by dsimp [K]; positivity
    refine ⟨K,kp,?_⟩
    intro n x y
    have split := abs_sub_le (H n x.1.val x.2.val) (H n y.1.val x.2.val) (H n y.1.val y.2.val)
    have ordered (c d : Icc a b) (cd : c.val≤d.val) :=
      rule (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n) c.val d.val M x.2.val (lp n) cd
        (fun t ht => pos n t ⟨c.property.1.trans ht.1,ht.2.trans d.property.2⟩)
        (nv n) (et n) x.2.property (fun t ht => mass n t ⟨c.property.1.trans ht.1,ht.2.trans d.property.2⟩)
    have T : |H n x.1.val x.2.val-H n y.1.val x.2.val|≤f s+|x.1.val-y.1.val| *K := by
      rcases le_total y.1.val x.1.val with h|h
      · simpa only [abs_of_nonneg (sub_nonneg.mpr h)] using ordered y.1 x.1 h
      · rw [abs_sub_comm (H n x.1.val x.2.val),abs_sub_comm x.1.val,abs_of_nonneg (sub_nonneg.mpr h)]
        exact ordered x.1 y.1 h
    have box (z : Z) : z.2.val∈Icc (-1:ℝ) 1 := ⟨by linarith only [z.2.property.1],by linarith only [z.2.property.2]⟩
    have X := local_height_space_mass (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n) y.1.val (lp n)
      (pos n _ y.1.property) x.2.val (box x) y.2.val (box y)
    have dt : |x.1.val-y.1.val|≤dist x y := le_max_left .. 
    have dx : |x.2.val-y.2.val|≤dist x y := le_max_right ..
    have X' := X.trans (mul_le_mul (Real.sqrt_le_sqrt dx) (Real.sqrt_le_sqrt (mass n _ y.1.property)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    dsimp only [v]; rw [sub_sub_sub_cancel_right]
    have ft : f s<ε := (le_abs_self _).trans_lt tol
    nlinarith only [split,T,X',ft,mul_le_mul_of_nonneg_right dt kp]
end KS.Stability