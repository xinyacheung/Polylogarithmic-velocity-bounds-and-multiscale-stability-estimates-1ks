import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open Set MeasureTheory
namespace KS.Stability

/-- Entire mass of the symmetric decay envelope. -/
theorem reverse_joint_exp_abs_mass {c : ℝ} (cp : 0<c) :
    let F:=fun x : ℝ=>Real.exp (-c*|x|)
    Integrable F ∧ (∫ x,F x)=2/c := by
  intro F
  have pI : IntegrableOn F (Ioi 0) := (integrableOn_exp_mul_Ioi (neg_neg_of_pos cp) 0).congr_fun
    (fun x hx=>by dsimp only [F];rw [abs_of_pos hx]) measurableSet_Ioi
  have nI : IntegrableOn F (Iic 0) := (integrableOn_exp_mul_Iic cp 0).congr_fun
    (fun x hx=>by dsimp only [F];rw [abs_of_nonpos hx,neg_mul_neg]) measurableSet_Iic
  have i : Integrable F := by
    have union:=nI.union pI
    rw [show Iic (0:ℝ)∪Ioi 0=univ by ext x; simp,integrableOn_univ] at union
    exact union
  have p : (∫ x in Ioi 0,F x)=∫ x in Ioi 0,Real.exp (-c*x) :=
    setIntegral_congr_fun measurableSet_Ioi (fun x hx=>by dsimp only [F];rw [abs_of_pos hx])
  have n : (∫ x in Iic 0,F x)=∫ x in Iic 0,Real.exp (c*x) :=
    setIntegral_congr_fun measurableSet_Iic (fun x hx=>by dsimp only [F];rw [abs_of_nonpos hx,neg_mul_neg])
  have total:=integral_add_compl (s:=Iic (0:ℝ)) measurableSet_Iic i
  rw [compl_Iic,p,n,integral_exp_mul_Ioi (neg_neg_of_pos cp),integral_exp_mul_Iic cp] at total
  refine ⟨i,?_⟩
  rw [←total];simp;ring

end KS.Stability
