import KS.Stability.FiniteIntervals.HLPressureFlux
import KS.Stability.FiniteIntervals.ProtectedHLEntropySource
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- Uniform signed boundary flux bound. Input jets are the natural jets
u'/L,u''/L²,u'''/L³. The ratio η²/ν may grow with the physical window. -/
theorem finite_HL_ring_flux_bound (R eps : ℝ) (hR : 2≤R) :
    ∃ B : ℝ,0≤B ∧ ∀ (u psix : ℝ → ℝ) (x m V D r L temp : ℝ),
      1≤L → 0<temp → 1/L≤temp → temp≤1 → r^2≤1 →
      |m|≤R → |u x-m|≤R → |psix x-m|≤R → |V|≤R → |D|≤R →
      |deriv u x/L|≤R → |iteratedDeriv 2 u x/L^2|≤R → |iteratedDeriv 3 u x/L^3|≤R →
      let ν := (L^3)⁻¹
      let η := r^2/L
      |hLPressureFlux u psix x m V D ν η eps temp|+
      |finiteProtectedHLEntropyFlux (u x) m-finiteProtectedHLEntropyStress u ν η m x-m*V/2|+
      |((u x-m)^2-V)/2| ≤ B := by
  let f := fun z : Fin 12 → ℝ =>
    let v := z 0
    let m := z 1
    let V := z 2
    let D := z 3
    let φ := z 4
    let u₁ := z 5
    let u₂ := z 6
    let u₃ := z 7
    let i := z 8
    let k := z 9
    let a := z 10
    let t := z 11
    let P := φ*v-(v^2+V)/2
    let G := v^3/3+D^2*v
    let H := φ*(v^4/12+D^2*v^2/2)-v^5/15-D^2*v^3/3
    let g := v^3/6-V*v/2
    |i*P*u₂ + (2/eps)*i*k*G*u₁-(2/eps)*i*k^2*H+t*a*v*u₁+a*i*g|+
      |m*(v^2/2)+v^3/3-(-v*u₃+u₁*u₂-a*v*u₁)-m*V/2|+|(v^2-V)/2|
  have cf : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=fun _ : Fin 12 => -R) (b:=fun _ => R)).exists_bound_of_continuousOn cf.continuousOn
  refine ⟨max B 0,le_max_right ..,?_⟩
  intro u psix x m V D r L temp hL hp ht ht₁ hr hm hv hψ hV hD h₁ h₂ h₃
  dsimp only
  let z : Fin 12 → ℝ := ![u x-m,m,V,D,psix x-m,deriv u x/L,iteratedDeriv 2 u x/L^2,
    iteratedDeriv 3 u x/L^3,1/L,1/(L*temp),r^2,temp]
  have lp : 0<L := zero_lt_one.trans_le hL
  have inv₁ : |1/L|≤R := by rw [abs_of_pos (by positivity)]; exact ((div_le_one lp).mpr hL).trans (by linarith)
  have inv₂ : |1/(L*temp)|≤R := by
    rw [abs_of_pos (by positivity)]
    apply le_trans ((div_le_one (mul_pos lp hp)).mpr _) (by linarith : (1:ℝ)≤R)
    simpa only [mul_comm] using (div_le_iff₀ lp).mp ht
  have ar : |r^2|≤R := by rw [abs_of_nonneg (sq_nonneg r)]; linarith only [hr,hR]
  have tr : |temp|≤R := by rw [abs_of_pos hp]; linarith only [ht₁,hR]
  have bnd (i) : |z i|≤R := by
    fin_cases i <;> first | exact hv | exact hm | exact hV | exact hD | exact hψ | exact h₁ | exact h₂ |
                            exact h₃ | exact inv₁ | exact inv₂ | exact ar | exact tr
  have Z := hB z ⟨fun i => (abs_le.mp (bnd i)).1,fun i => (abs_le.mp (bnd i)).2⟩
  have P : 0≤f z := by dsimp only [f]; positivity
  rw [Real.norm_eq_abs,abs_of_nonneg P] at Z
  apply le_trans _ (Z.trans (le_max_left ..))
  apply le_of_eq
  dsimp [f,z,hLPressureFlux,finiteProtectedHLEntropyStress,finiteProtectedHLEntropyFlux]
  congr 2 <;> congr 1 <;> simp only [div_eq_mul_inv,mul_inv_rev] <;> ring_nf
end KS.Stability
