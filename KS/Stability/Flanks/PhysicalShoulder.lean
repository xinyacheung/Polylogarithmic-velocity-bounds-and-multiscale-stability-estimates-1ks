import KS.Stability.Flanks.ProtectedSixth
import KS.Stability.Flanks.ShoulderHigherJets
import KS.Stability.Reverse.JointPhysicalJetTower
open Set Filter MeasureTheory SchwartzMap
open scoped Topology ContDiff
namespace KS.Stability

theorem macro_flank_physical_shoulder :
    ∃ B : ℝ,1≤B ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {t p k θ C l u x : ℝ},
    0<t → 0<k → 0<θ → θ≤1 → 1≤C → ∀ (S ψ : ℝ→ℝ),ContDiff ℝ 6 S → ContDiff ℝ 2 ψ →
    let U:=physicalKSHeightSlope φ hφ t
    let J:=Icc x (x+16*(θ^4/k))
    l≤x → x+16*(θ^4/k)≤u →
    (∀ y∈Ioo x (x+16*(θ^4/k)),ψ y=1) →
    (∀ y∈J,ProtectedActualFootPast φ hφ p t y (k^3)) →
    (∀ y∈J,|iteratedDeriv 6 S y|≤C*k^9) →
    (∫ y in l..u,(deriv (deriv (ψ*(U-S))) y)^2)≤C^2*k^9*θ^30 →
    let D:=fun j=>|iteratedDeriv j U x-iteratedDeriv j S x|
    D 2≤99361*(B+C)*k^5*θ^13 ∧ D 3≤6210*(B+C)*k^6*θ^9 ∧ D 4≤388*(B+C)*k^7*θ^5 := by
  obtain ⟨B,hB,H⟩:=macro_flank_protected_sixth
  refine ⟨B,hB,?_⟩
  intro φ hφ t p k θ C l u x tp kp θp θ1 C1 S ψ cS cψ U J lx xu flat past six cost D
  let f:=U-S
  have cU : ContDiff ℝ 6 U:=reverse_joint_physical_positive_jet_smooth φ hφ tp 6
  have cf : ContDiff ℝ 6 f:=cU.sub cS
  have c2 : ContDiff ℝ 2 f:=cf.of_le (by norm_num)
  have cut : ContDiff ℝ 2 (ψ*f):=cψ.mul c2
  have jc : Continuous (deriv (deriv (ψ*f))):=(show ContDiff ℝ 0 _ from cut.deriv'.deriv').continuous
  let e:=x+16*(θ^4/k)
  have xe : x≤e:=by dsimp only [e];exact le_add_of_nonneg_right (by positivity)
  have sub:=intervalIntegral.integral_mono_interval (μ:=volume) (f:=fun y=>(deriv (deriv (ψ*f)) y)^2)
    lx xe xu (Eventually.of_forall (fun _=>sq_nonneg _)) ((jc.pow 2).intervalIntegrable _ _)
  have eq : (∫ y in x..e,(iteratedDeriv 2 f y)^2)=∫ y in x..e,(deriv (deriv (ψ*f)) y)^2:=by
    rw [intervalIntegral.integral_of_le xe,intervalIntegral.integral_of_le xe,←Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ:=volume))]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioo (a:=x) (b:=e))] with y hy
    have interior : ∀ᶠ z in 𝓝 y,z∈Ioo x e:=Ioo_mem_nhds hy.1 hy.2
    have same : f=ᶠ[𝓝 y] ψ*f:=interior.mono fun z hz=>by change f z=ψ z*f z;rw [flat z hz,one_mul]
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using congrArg (·^2) same.deriv.deriv_eq
  have C0:=zero_le_one.trans C1
  have BC : 0≤B+C:=by linarith only [hB,C1]
  have hi (y : ℝ) (hy : y∈J) : |iteratedDeriv 6 f y|≤(B+C)*k^9:=by
    rw [show iteratedDeriv 6 f y=_ from iteratedDeriv_sub (x:=y) cU.contDiffAt cS.contDiffAt]
    have h:=(H (past y hy)).trans_eq (show B*(k^3)^3=B*k^9 by ring)
    exact (abs_sub _ _).trans ((add_le_add h (six y hy)).trans_eq (by ring))
  have small : (∫ y in x..e,(iteratedDeriv 2 f y)^2)≤(B+C)^2*k^9*θ^30:=by
    apply (eq.le.trans (sub.trans cost)).trans
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg θp.le _)
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg kp.le _)
    exact pow_le_pow_left₀ C0 (by linarith only [hB]) _
  have decay:=macro_flank_shoulder_higher_jets f cf kp θp θ1 BC (le_refl x) (le_refl e) small hi
  have id (j : ℕ) (hj : j≤6) : iteratedDeriv j f x=iteratedDeriv j U x-iteratedDeriv j S x:=
    iteratedDeriv_sub ((cU.of_le (by exact_mod_cast hj)).contDiffAt) ((cS.of_le (by exact_mod_cast hj)).contDiffAt)
  dsimp only [D]
  simpa only [id 2 (by decide),id 3 (by decide),id 4 (by decide)] using decay
end KS.Stability
