import KS.Stability.FiniteIntervals.HLCoerciveFlux
open Set
namespace KS.Stability
/-- Uniform local bulk coercivity, retaining half of the weighted true
dissipation and the unsigned cubic flux. No pointwise cap on u or u' enters. -/
theorem local_dissipation_bulk_price {y ν η u d C H : ℝ} (hy : y∈Icc (-1:ℝ) 1)
    (nv : 0<ν) (n1 : ν≤1) (ep : 0≤η) (budget : η^2≤H*ν) (cp : 0≤C)
    (ck : ∀ i≤4, |finiteHLEnergyCutoff i y|≤C) :
    let K := finiteHLEnergyCutoff
    let A := -ν*K 0 y*d^2-(2*ν*K 2 y+η*K 0 y)*u*d+ν*K 4 y*u^2/2+K 1 y*u^3/3
    A+(ν/2)*K 0 y*d^2≤(9216+H+C/2)*u^2+(C/3)*|u|^3 := by
  intro K A
  let m := (1-y^2)^2
  let a := 16*ν*(7*y^2-1)+η*m
  have yb : y^2≤1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr hy.1)]
  have mp : 0≤m := sq_nonneg _
  have m1 : m≤1 := by dsimp [m]; nlinarith only [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr yb),sq_nonneg y]
  have k0 : K 0 y=m^2 := by change (1-y^2)^4=_; dsimp [m]; ring
  have ka : 2*ν*K 2 y+η*K 0 y=m*a := by simp only [K,finiteHLEnergyCutoff,m,a]; ring_nf
  have aabs : |a|≤96*ν+η := by
    have qabs : |7*y^2-1|≤6 := abs_le.mpr ⟨by nlinarith only [sq_nonneg y],by linarith only [yb]⟩
    calc
      _ ≤ |16*ν*(7*y^2-1)|+|η*m| := abs_add_le .. 
      _ ≤ 96*ν+η := by
        rw [abs_mul,abs_of_nonneg (by positivity : 0≤16*ν),abs_of_nonneg (mul_nonneg ep mp)]
        linarith only [mul_le_mul_of_nonneg_left qabs (show 0≤16*ν by positivity),mul_le_mul_of_nonneg_left m1 ep]
  have aa : a^2≤(18432+2*H)*ν := by
    have h := sq_le_sq' (abs_le.mp aabs).1 (abs_le.mp aabs).2
    nlinarith only [h,sq_nonneg (96*ν-η),budget,mul_le_mul_of_nonneg_left n1 nv.le]
  have mixed : -ν*m^2*d^2-(m*a)*u*d+(ν/2)*m^2*d^2≤(9216+H)*u^2 := by
    apply (le_of_mul_le_mul_left · nv)
    nlinarith only [sq_nonneg (ν*m*d+a*u),mul_le_mul_of_nonneg_right aa (sq_nonneg u)]
  have cubic : K 1 y*u^3≤C*|u|^3 := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_right (ck 1 (by decide)) (pow_nonneg (abs_nonneg _) 3)
  have quad : ν*K 4 y*u^2≤C*u^2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (ck 4 (by decide))) nv.le).trans (by nlinarith only [mul_le_mul_of_nonneg_right n1 cp])
  dsimp only [A]
  rw [ka,k0]
  linarith only [mixed,cubic,quad]
end KS.Stability
