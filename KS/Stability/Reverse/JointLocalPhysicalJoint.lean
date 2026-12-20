import KS.Stability.Reverse.JointPhysicalJetTower
import KS.Stability.PhysicalSpace.ActualNormalizedCutoffFourier
open Set Filter MeasureTheory
open scoped FourierTransform ContDiff NNReal Topology
namespace KS.Stability

theorem reverse_joint_local_physical_joint (φ : H1)
    (hφ : star (h1ToL2 φ)=h1ToL2 φ) (n : ℕ) :
    ContinuousOn (fun z : ℝ × ℝ => iteratedDeriv n (physicalKSHeightSlope φ hφ z.1) z.2)
      (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
  intro z hz
  have zp : 0<z.1 := hz.1
  let a : ℝ≥0 := ⟨z.1/2, by linarith only [zp]⟩
  let T : ℝ≥0 := ⟨z.1+1, by linarith only [zp]⟩
  have ap : 0<a := by change 0<z.1/2; linarith only [zp]
  have at' : a≤T := by change z.1/2≤z.1+1; linarith only [zp]
  obtain ⟨U,_,hs⟩ := reverse_joint_physical_jet_tower φ hφ n a T ap at'
  let S := projIcc a.val T.val at'
  let G := fun p : ℝ × ℝ => (2*h2Representative0 (U n (S p.1)) p.2).re
  have cs : Continuous S := continuous_projIcc
  have cg : Continuous G := Complex.continuous_re.comp (continuous_const.mul
    ((h2Representative0.continuous.comp ((U n).continuous.comp (cs.comp continuous_fst))).eval continuous_snd))
  apply ContinuousAt.continuousWithinAt
  apply cg.continuousAt.congr_of_eventuallyEq
  have nh : ∀ᶠ p : ℝ × ℝ in 𝓝 z, p.1∈Ioo a.val T.val :=
    (continuous_fst.tendsto z) (Ioo_mem_nhds (by change z.1/2<z.1; linarith only [zp])
      (by change z.1<z.1+1; linarith))
  filter_upwards [nh] with p hp
  have e := (hs (S p.1)).1 n le_rfl p.2
  have st : (S p.1:ℝ)=p.1 := congrArg Subtype.val (projIcc_of_mem (a:=a.val) (b:=T.val) at' ⟨hp.1.le,hp.2.le⟩)
  rw [st] at e
  exact congrArg Complex.re e

theorem reverse_joint_local_normalized_smooth {φ : H1} {hφ} {p s x₀ r τ : ℝ}
    (ht : 0<s+r^4*τ) : ContDiff ℝ 6 (physicalKSNormalizedVelocity φ hφ p s x₀ r τ) := by
  unfold physicalKSNormalizedVelocity
  exact contDiff_const.mul (((reverse_joint_physical_positive_jet_smooth φ hφ ht 6).comp
    (by fun_prop)).sub contDiff_const)

theorem reverse_joint_local_normalized_formula (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) {p s x₀ r τ : ℝ} (ht : 0 < s+r^4*τ)
    (n : ℕ) (hn : n ≤ 6) (x : ℝ) :
    iteratedDeriv n (physicalKSNormalizedVelocity φ hφ p s x₀ r τ) x =
      r^3*r^n*iteratedDeriv n (physicalKSHeightSlope φ hφ (s+r^4*τ))
        (x₀+r*x+p*((s+r^4*τ)-s)) - if n=0 then r^3*p else 0 := by
  let t := s+r^4*τ
  let W := physicalKSHeightSlope φ hφ t
  let a := fun z : ℝ => x₀+z+p*(t-s)
  let V := fun z : ℝ => W (a z)-p
  have hV : ContDiff ℝ 6 V :=
    ((reverse_joint_physical_positive_jet_smooth φ hφ ht 6).comp (by show ContDiff ℝ 6 a; dsimp [a]; fun_prop)).sub contDiff_const
  have e : physicalKSNormalizedVelocity φ hφ p s x₀ r τ = fun z => r^3*V (r*z) := by
    rfl
  have hj : ContDiff ℝ n V := hV.of_le (by exact_mod_cast hn)
  have he := congrFun (iteratedDeriv_comp_const_mul hj r) x
  rw [e,iteratedDeriv_const_mul_field (r^3) (fun z => V (r*z)),he]
  by_cases hn₀ : n=0
  · subst n
    simp only [iteratedDeriv_zero,pow_zero,mul_one,ite_true,V,W,a,t]
    ring
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn₀
    have e₁ : V = fun z => -p+W (z+(x₀+p*(t-s))) := by
      funext z
      unfold V a
      rw [show x₀+z+p*(t-s) = z+(x₀+p*(t-s)) by ring]
      ring
    rw [e₁,iteratedDeriv_const_add hpos,iteratedDeriv_comp_add_const,ite_eq_right hn₀,sub_zero]
    change r^3*(r^n*iteratedDeriv n W (r*x+(x₀+p*(t-s)))) = _
    rw [show r*x+(x₀+p*(t-s)) = x₀+r*x+p*(t-s) by ring]
    ring

/-- Continuity of the normalized true spatial jets used by the local
Fourier argument. -/
theorem reverse_joint_local_normalized_joint (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) (p s x₀ r : ℝ) (n : ℕ) (hn : n ≤ 6) :
    ContinuousOn (fun z : ℝ × ℝ => iteratedDeriv n
      (physicalKSNormalizedVelocity φ hφ p s x₀ r z.1) z.2)
      {z : ℝ × ℝ | 0 < s+r^4*z.1} := by
  let A := fun z : ℝ × ℝ => (s+r^4*z.1,x₀+r*z.2+p*((s+r^4*z.1)-s))
  have hA : Continuous A := by dsimp [A]; fun_prop
  have hJ := (reverse_joint_local_physical_joint φ hφ n).comp hA.continuousOn
    (fun z hz => show A z ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) from ⟨hz,mem_univ _⟩)
  have hc : ContinuousOn (fun z : ℝ × ℝ =>
      r^3*r^n*iteratedDeriv n (physicalKSHeightSlope φ hφ (A z).1) (A z).2 -
        if n=0 then r^3*p else 0) {z : ℝ × ℝ | 0 < s+r^4*z.1} :=
    (continuousOn_const.mul hJ).sub continuousOn_const
  exact hc.congr fun z hz => reverse_joint_local_normalized_formula φ hφ hz n hn z.2


end KS.Stability
