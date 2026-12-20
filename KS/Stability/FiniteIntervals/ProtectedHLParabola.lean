import KS.Stability.FiniteIntervals.ProtectedHLContact
import KS.Stability.FiniteIntervals.ProtectedHLBarrier

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology

namespace KS.Stability

noncomputable def finiteProtectedHLParabola (C b x : ℝ) (I : ℝ → ℝ)
    (t y : ℝ) : ℝ := C-(y-x)^2/(2*(b-t))-I t

theorem finiteProtectedHLParabola_time {C b x t y d : ℝ} {I : ℝ → ℝ}
    (ht : t<b) (hI : HasDerivAt I d t) :
    HasDerivAt (fun s => finiteProtectedHLParabola C b x I s y)
      (-((y-x)^2/(2*(b-t)^2))-d) t := by
  have hden : 2*(b-t)≠0 := by positivity
  have hh := ((hasDerivAt_const t C).sub
    ((hasDerivAt_const t ((y-x)^2)).div
      (((hasDerivAt_const t b).sub (hasDerivAt_id t)).const_mul 2) hden)).sub hI
  convert hh using 1
  · funext s
    simp only [finiteProtectedHLParabola,Pi.sub_apply,Pi.div_apply,id_eq]
  · simp only [Pi.sub_apply,id_eq]
    field_simp [(sub_pos.mpr ht).ne']
    ring

theorem finiteProtectedHLParabola_space {C b x t y : ℝ} {I : ℝ → ℝ} (ht : t<b) :
    HasDerivAt (finiteProtectedHLParabola C b x I t)
      (-(y-x)/(b-t)) y := by
  have hh := ((hasDerivAt_const y C).sub
    ((((hasDerivAt_id y).sub_const x).pow 2).div_const (2*(b-t)))).sub_const (I t)
  convert hh using 1
  · funext z
    simp only [finiteProtectedHLParabola,Pi.sub_apply,Pi.pow_apply,id_eq]
  · simp only [id_eq]
    norm_num
    field_simp [(sub_pos.mpr ht).ne']
    ring

/-- A backward parabola at a genuine interior spacetime contact has
exact deficit I'. No coarse time modulus enters this identity. -/
theorem physicalKS_finiteProtectedHL_parabola_contact (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch C b x : ℝ)
    {I : ℝ → ℝ} {t y d : ℝ} (ht : 0<t) (htb : t<b) (hI : HasDerivAt I d t)
    (hm : IsLocalMin (fun z : ℝ × ℝ =>
      physicalKSGalileanHeight φ hφ p epoch z.1 z.2-
      finiteProtectedHLParabola C b x I z.1 z.2) (t,y)) :
    d= -physicalKSHeightLinearTerm φ hφ t (y+p*(t-epoch)) := by
  have hh := (physicalKS_finiteProtectedHL_contact_defect φ hφ p epoch
    (finiteProtectedHLParabola C b x I) ht hm
    (finiteProtectedHLParabola_time htb hI)
    (finiteProtectedHLParabola_space htb)).2
  have he : -(-((y-x)^2/(2*(b-t)^2))-d)-(-(y-x)/(b-t))^2/2=d := by
    field_simp [(sub_pos.mpr htb).ne']
    ring
  rwa [he] at hh


end KS.Stability
