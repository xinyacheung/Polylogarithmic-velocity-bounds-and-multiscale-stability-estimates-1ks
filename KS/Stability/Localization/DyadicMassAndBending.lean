import KS.Stability.Localization.FirstJetCutoff
import KS.Stability.Localization.FirstJetInterpolation
import KS.Stability.Localization.DyadicActualSlice
open Set MeasureTheory
open scoped BigOperators
namespace KS.Stability
/-- Local interaction L2/L5 at a genuine time slice. All shifts and
their centers stay in the same interval; only triple width is charged. -/
theorem local_dyadic_mass_and_bending :
    ∃ C : ℝ, 0≤C ∧ ∀ (u : ℝ → ℝ), ContDiff ℝ 2 u → ∀ (c B : ℝ),0<B →
    ∀ (s : Finset ℤ) (D : ℤ → Set (ℝ × ℝ)), (∀ i∈s,(D i).Nonempty) →
    (∀ i∈s,∀ z∈D i,((Real.sqrt 2)^i)^2≤z.2 ∧ z.2≤2*((Real.sqrt 2)^i)^2 ∧
      Ioc z.1 (z.1+z.2)⊆Icc (c-B) (c+B)) →
    let G := fun z : ℝ × ℝ => ((∫ t in z.1..z.1+z.2,u t)/Real.sqrt z.2)^2
    let V := fun z : ℝ × ℝ => ((u (z.1+z.2)-u z.1)/Real.sqrt z.2)^2
    let m := ∫ x in c-3*B..c+3*B,(u x)^2
    let d := ∫ x in c-3*B..c+3*B,(deriv (deriv u) x)^2
    (∑ i∈s,sSup (G '' D i))≤C*m ∧
    (∑ i∈s,sSup (V '' D i))≤C*(Real.sqrt m*Real.sqrt d+m/B^2) := by
  obtain ⟨K,hK,rule⟩ := local_first_jet_cutoff
  let q := (Real.sqrt 2)⁻¹
  let J := 2*((1-q)⁻¹+(1-q)⁻¹*q)
  have lp : 1<Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  have qp : 0≤q := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have lq : q<1 := (inv_lt_one₀ (zero_lt_one.trans lp)).mpr lp
  have jp : 0≤J := by have p := sub_pos.mpr lq; dsimp only [J]; positivity
  let C := J*(1+K)
  have jc : J≤C := by dsimp only [C]; nlinarith only [mul_nonneg jp hK]
  refine ⟨C,jp.trans jc,?_⟩
  intro u su c B bp s D ne widths G V m d
  let w := fun x => hLUnitBump ((x-c)/B)
  obtain ⟨sw,nn,one,bounds,wa,wb,da,db⟩ := rule c B bp
  have ab : c-3*B≤c+3*B := by linarith
  have cd : c-B≤c+B := by linarith
  have du := su.continuous_deriv (by norm_num)
  have cut := local_first_jet_interpolation u w su sw ab bounds wa wb da db
  have widen (f : ℝ → ℝ) (cf : Continuous f) (pos : ∀ x,0≤f x) :=
    intervalIntegral.integral_mono_interval (μ:=volume) (f:=f) (show c-3*B≤c-B by linarith) cd
      (show c+B≤c+3*B by linarith) (Filter.Eventually.of_forall pos) (cf.intervalIntegrable _ _)
  have init := local_dyadic_actual_slice u su (c-B) (c+B) s D ne widths
  simp only [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le cd] at init
  have M := widen _ (su.continuous.pow 2) (fun _ => sq_nonneg _)
  have mass : 0≤m := intervalIntegral.integral_nonneg ab (fun _ _ => sq_nonneg _)
  have bend : 0≤d := intervalIntegral.integral_nonneg ab (fun _ _ => sq_nonneg _)
  have low : (∫ x in c-B..c+B,(deriv u x)^2)≤∫ x in c-3*B..c+3*B,w x*(deriv u x)^2 := by
    calc _ = ∫ x in c-B..c+B,w x*(deriv u x)^2 := by
           apply intervalIntegral.integral_congr; rw [uIcc_of_le cd]; intro x hx; change _=w x*_; rw [show w x=1 from one x hx,one_mul]
         _ ≤ _ := widen _ (sw.continuous.mul (du.pow 2)) (fun x => mul_nonneg (nn x) (sq_nonneg _))
  refine ⟨init.1.trans ((mul_le_mul_of_nonneg_left M jp).trans (mul_le_mul_of_nonneg_right jc mass)),?_⟩
  apply init.2.trans ((mul_le_mul_of_nonneg_left (low.trans cut) jp).trans ?_)
  change J*(Real.sqrt m*Real.sqrt d+(K/B^2/2)*m)≤C*(Real.sqrt m*Real.sqrt d+m/B^2)
  have mn : 0≤m/B^2 := div_nonneg mass (sq_nonneg _)
  have Jk : J*(K/2)≤C := by dsimp only [C]; nlinarith only [jp,mul_nonneg jp hK]
  calc _ = J*(Real.sqrt m*Real.sqrt d)+(J*(K/2))*(m/B^2) := by ring
       _ ≤ C*(Real.sqrt m*Real.sqrt d)+C*(m/B^2) := add_le_add
         (mul_le_mul_of_nonneg_right jc (mul_nonneg (Real.sqrt_nonneg m) (Real.sqrt_nonneg d))) (mul_le_mul_of_nonneg_right Jk mn)
       _ = _ := by ring
end KS.Stability

