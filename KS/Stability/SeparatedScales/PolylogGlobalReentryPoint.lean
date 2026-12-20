import KS.Stability.Localization.TrueParentContraction
import KS.Stability.FiniteIntervals.HLReentryActualPoint
import KS.Stability.FiniteIntervals.HLReentryOrbitMass
open Set MeasureTheory Finset
namespace KS.Stability
/-- Uniform local mass on the whole line supplies every ancestral
ball at once. The endpoint is the true unweighted physical slope. -/
theorem polylog_global_reentry_point :
    ∃ J : ℝ,1≤J ∧ ∀ {C d l F η : ℝ}, 1≤C → 0<d → 0<l →
    KSLocalParentContraction C d l F η →
    ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (b x r B : ℝ) (n : ℕ),
    0<r → r^2≤1 → 0<b-1/2-4*r^4 → 0<B →
    let k := r*B
    let ki := fun i : ℕ => d^i*k
    let bi := fun i : ℕ => (d*l)^i*B
    let ri := fun i : ℕ => r/ki i
    (∀ s∈Icc (b-1/2-4*r^4) b,∀ z,|physicalKSHeightSlope φ hφ s z|≤(r^3)⁻¹) →
    (∀ s∈Icc (b-1/2) b,∀ z,(∫ y in z-1..z+1,(physicalKSHeightSlope φ hφ s y)^2)≤B^5) →
    (∀ i<n,F≤bi i ∧ (ri i)^2*(bi i)^(3/4:ℝ)≤η) →
    (∑ i∈range n,(ri i)^4*(bi i)^(3/2:ℝ))≤1/2 →
    1≤bi n/ki n →
    |r^3*physicalKSHeightSlope φ hφ b x|^3≤4*J*(ki n)^5 := by
  obtain ⟨J,J1,point⟩ := finite_HL_reentry_actual_point
  obtain ⟨P,P1,prop⟩ := finite_HL_reentry_from_parent_criterion
  refine ⟨J,J1,?_⟩
  intro C d l F η C1 dp lp parent φ hφ b x r B n rp r1 past bp k ki bi ri cap initial scale time radius
  let M := (r^3)⁻¹
  let W := fun i : ℕ => C*bi i*(1+Real.log (2+P*(1+(ki i)⁻¹^5)+bi i))
  let S := ∑ i∈range n,ri i*W i
  have kiPos (i : ℕ) : 0<ki i := mul_pos (pow_pos dp i) (mul_pos rp bp)
  have biPos (i : ℕ) : 0<bi i := mul_pos (pow_pos (mul_pos dp lp) i) bp
  have riPos (i : ℕ) : 0<ri i := div_pos rp (kiPos i)
  have wp (i : ℕ) : 0≤W i := by
    have posA : 0≤P*(1+(ki i)⁻¹^5) := by have := (kiPos i).le; positivity
    have lg := Real.log_nonneg (by linarith only [posA,(biPos i).le] : 1≤2+P*(1+(ki i)⁻¹^5)+bi i)
    dsimp only [W]; exact mul_nonneg (mul_nonneg (zero_le_one.trans C1) (biPos i).le) (by linarith)
  have sp : 0≤S := sum_nonneg fun i _ => mul_nonneg (riPos i).le (wp i)
  let L := x-(S+M*(1/2))-r
  let R := x+(S+M*(1/2))+r
  have mpos : 0≤M := inv_nonneg.mpr (pow_nonneg rp.le _)
  have cap' (s : ℝ) (hs : s∈Icc (b-1/2-4*r^4) b) (z : ℝ) (_ : z∈Icc (L-8*r) (R+8*r)) :
      |physicalKSGalileanVelocity φ hφ 0 0 s z|≤M := by simpa [physicalKSGalileanVelocity,M] using cap s hs z
  have init (s : ℝ) (hs : s∈Icc (b-1/2) b) (z : ℝ) :
      (ri 0)^5*(∫ y in z-ri 0*bi 0..z+ri 0*bi 0,(physicalKSGalileanVelocity φ hφ (0+0) 0 s y)^2)≤1 := by
    have r0 : ri 0=B⁻¹ := by dsimp [ri,ki,k]; field_simp
    have rad : ri 0*bi 0=1 := by simp [r0,bi,bp.ne']
    rw [rad,r0,inv_pow,←div_eq_inv_mul,div_le_one (pow_pos bp _)]
    simpa [physicalKSGalileanVelocity] using initial s hs z
  have last := prop C1 dp lp parent φ hφ 0 0 0 (b-1/2) b L R x r k B (1/2) S rp r1 past
    (mul_pos rp bp) bp (by norm_num) sp (by simpa only [abs_zero] using mpos) cap' le_rfl
    (by dsimp only [L]; linarith) (by dsimp only [R]; linarith)
    (fun s hs z _ => init s hs z) n scale b ⟨by linarith only [time],le_rfl⟩ x
    (by change |x-(x-0*(b-0))|≤S-S; simp)
  have eq := finite_HL_reentry_orbit_mass φ hφ 0 0 b x (ri n) 0 0 (bi n) (riPos n)
  have norm : (∫ y in -(bi n)..bi n,(physicalKSNormalizedVelocity φ hφ 0 b x (ri n) 0 y)^2)≤1 := by
    simp only [zero_mul,add_zero,mul_zero,zero_sub,zero_add] at eq
    rw [eq]; simpa only [zero_add] using last
  have endp := point φ hφ 0 0 0 (b-1/2) b L R x b r (ki n) (bi n) rp r1 past ⟨by linarith,le_rfl⟩
    (by dsimp only [L]; linarith) (by dsimp only [R]; linarith) (kiPos n) radius (by simpa only [abs_zero] using mpos) cap'
    (by simpa only [zero_add,zero_mul,add_zero] using norm)
  simpa [physicalKSGalileanVelocity] using endp

end KS.Stability