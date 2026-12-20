import KS.Stability.Reverse.JointActualLayerMoments
import KS.Stability.Reverse.JointCorePerturbation
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

private theorem mixed_material_price {A a Θ Δ Λ cap ε δ : ℝ} (e : 0<ε) (d : 0<δ)
    (ht : 0≤Θ) (hD : 0≤Δ) (ha : a^2≤cap) (A₂ : A^2≤(Θ/4)*Δ) (A₄ : A^4≤Λ^3*Δ/4) :
    (1+ε⁻¹)*(8*a^2*A^2+2*A^4)+2*|a*A|≤
      ((1+ε⁻¹)*(2*cap*Θ+Λ^3/2)+δ)*Δ+Θ*cap/(4*δ) := by
  have cap₀ := (sq_nonneg a).trans ha
  have aA : a^2*A^2≤cap*(Θ/4*Δ) :=
    mul_le_mul ha A₂ (sq_nonneg _) cap₀
  let k := Θ*cap/(4*δ)
  have kp : 0≤k := div_nonneg (mul_nonneg ht cap₀) (by positivity)
  have id : 4*δ*k=Θ*cap := by dsimp [k]; field_simp
  have v₁ : (2*|a*A|)^2≤Θ*cap*Δ := by rw [mul_pow,sq_abs,mul_pow]; nlinarith only [aA]
  have v₂ : Θ*cap*Δ≤(δ*Δ+k)^2 := by rw [←id]; nlinarith only [sq_nonneg (δ*Δ-k)]
  have cross := le_of_sq_le_sq (v₁.trans v₂) (add_nonneg (mul_nonneg d.le hD) kp)
  have kε : 0≤1+ε⁻¹ := by positivity
  have H := mul_le_mul_of_nonneg_left (show 8*a^2*A^2+2*A^4≤(2*cap*Θ+Λ^3/2)*Δ by
    linarith only [aA,A₄]) kε
  dsimp only [k] at cross
  linarith only [cross,H]

/-- At each matched true core point, the two squared mixed slopes
and the signed lower-order cross spend one share of the same actual
ancestor material; the derivative mixed cost is left visible. -/
theorem reverse_joint_core_mixed_material {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) {t l w : ℝ} (ht : 0<t)
    (htI : ∀ i,t∈Icc (j i).a (j i).b) (hθ : ∀ i,0≤(j i).θ)
    (hBuf : ∀ i y,y∈Icc l (l+w) → y+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)))
    (x : ℝ) (hx : x∈Icc l (l+w)) (a da dA q Y D Z cap ε δ : ℝ)
    (hcap : a^2≤cap) (he : 0<ε) (hd : 0<δ) :
    let A := deriv (fun ξ => ∑ i,(j i).observe 0 0 ξ t) x
    let Δ := ∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
    let Θ := ∑ i,(j i).θ
    let Λ := ∑ i,(j i).θ*((j i).L:ℝ)^(2/3:ℝ)
    jointSpatialDensity (a+A) (da+dA) q Y D Z≤
      jointSpatialDensity a da q Y D Z+ε*((Z+a^2*Y)^2+(2*a*D+da*Y)^2)+
      (((1+ε⁻¹)*(2*cap*Θ+Λ^3/2)+δ)*Δ+Θ*cap/(4*δ))*Y^2+
      (1+ε⁻¹)*(8*A^2*D^2+2*dA^2*Y^2) := by
  intro A Δ Θ Λ
  have H := reverse_joint_actual_layer_moments j ht htI hθ hBuf x hx
  have M := mixed_material_price (A:=A) (Θ:=Θ) (Δ:=Δ) (Λ:=Λ) he hd
    (Finset.sum_nonneg fun i _ => hθ i) (Finset.sum_nonneg fun i _ => mul_nonneg (hθ i) (sq_nonneg _))
    hcap H.2 H.1
  have E := reverse_joint_core_perturbation ε he a A da dA q Y D Z
  dsimp only at E
  linarith only [E,mul_le_mul_of_nonneg_right M (sq_nonneg Y)]

end KS.Stability

