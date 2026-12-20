import KS.Stability.SeparatedScales.PolylogFirstMassToPoint
import KS.Stability.SeparatedScales.PolylogFirstCrossing
open Filter Real Set MeasureTheory
namespace KS.Stability
/-- Freeze the supremum of the same true orbit before making the
logarithmic alternative. The early bound and mass coefficient precede
the horizon. No attainment of the spatial supremum is required. -/
theorem polylog_physical_first_crossing (K E m : ℝ) (kp : 0<K) :
    ∃ C : ℝ,1≤C ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (T : ℝ),0≤T →
    (∃ A : ℝ,∀ s∈Icc 1 T,∀ z,|physicalKSHeightSlope φ hφ s z|≤A) →
    (∀ s∈Icc (1:ℝ) 4,∀ z,|physicalKSHeightSlope φ hφ s z|≤E) →
    (∀ M : ℝ,m≤M → 1≤M → Real.log (2+M*T)≤M^(1/32:ℝ) →
      (∀ s∈Icc 1 T,∀ z,|physicalKSHeightSlope φ hφ s z|≤M) →
      ∀ s∈Icc (7/2:ℝ) T,∀ z,(∫ y in z-1..z+1,(physicalKSHeightSlope φ hφ s y)^2)≤(K*M^(599/1500:ℝ))^5) →
    ∃ M : ℝ,1≤M ∧ M≤C*(1+Real.log (2+T))^32 ∧ ∀ s∈Icc 1 T,∀ z,|physicalKSHeightSlope φ hφ s z|≤M := by
  obtain ⟨N,high⟩ := eventually_atTop.1 (polylog_first_mass_to_point K kp)
  let cutoff := max (max m N) (max 4 (4*E))
  obtain ⟨C,c1,excl⟩ := actual_polylog_from_first_crossing cutoff
  refine ⟨C,c1,?_⟩
  intro φ hφ T t0 finite early first
  obtain ⟨A,cap⟩ := finite
  let S : Set ℝ := insert 0 {u | ∃ s∈Icc 1 T,∃ z, u=|physicalKSHeightSlope φ hφ s z|}
  have mem0 : 0∈S := mem_insert ..
  have bd : BddAbove S := by
    refine ⟨max 0 A,?_⟩
    rintro u (hu|⟨s,hs,z,rfl⟩)
    · exact hu ▸ le_max_left ..
    · exact (cap s hs z).trans (le_max_right ..)
  let M := 1+sSup S
  have one : 1≤M := by dsimp [M]; linarith only [le_csSup bd mem0]
  have major (s : ℝ) (hs : s∈Icc 1 T) (z : ℝ) : |physicalKSHeightSlope φ hφ s z|≤M := by
    have mem : |physicalKSHeightSlope φ hφ s z|∈S := Or.inr ⟨s,hs,z,rfl⟩
    dsimp only [M]; linarith only [le_csSup bd mem]
  refine ⟨M,one,excl M T one t0 ?_,major⟩
  intro big
  by_contra! hlog
  have mn : max m N≤M := (le_max_left ..).trans big
  have mg : max 4 (4*E)≤M := (le_max_right ..).trans big
  have rule := high M ((le_max_right ..).trans mn)
  have mass := first M ((le_max_left ..).trans mn) one hlog major
  have upper : sSup S≤M/4 := by
    apply csSup_le ⟨0,mem0⟩
    rintro u (hu|⟨s,hs,z,rfl⟩)
    · rw [hu];linarith
    · rcases le_or_gt 4 s with late|start
      · exact rule φ hφ s z late (fun t ht => major t ⟨ht.1,ht.2.trans hs.2⟩)
          (fun t ht => mass t ⟨by linarith only [ht.1,late],ht.2.trans hs.2⟩)
      · exact (early s ⟨hs.1,start.le⟩ z).trans (by linarith only [(le_max_right 4 (4*E)).trans mg])
  have big4 := (le_max_left 4 (4*E)).trans mg
  dsimp only [M] at upper big4
  linarith
end KS.Stability