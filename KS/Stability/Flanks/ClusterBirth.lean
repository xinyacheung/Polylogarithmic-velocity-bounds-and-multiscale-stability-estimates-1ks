import KS.Stability.Flanks.StickyClusters
open Set
namespace KS.Stability

theorem macro_flank_cluster_birth {a b : ℝ} (X Y : ℝ→ℝ)
    (cx : ContinuousOn X (Icc a b)) (cy : ContinuousOn Y (Icc a b))
    (meet : ∃ t∈Icc a b,X t=Y t)
    (stay : ∀ s∈Icc a b,∀ t∈Icc s b,X s=Y s → X t=Y t) :
    ∃ c∈Icc a b,∀ t∈Icc a b,X t=Y t ↔ c≤t := by
  obtain ⟨s,hs,eq⟩:=meet
  have ab:=hs.1.trans hs.2
  let clip:=fun t : ℝ=>max a (min t b)
  have cc : Continuous clip:=continuous_const.max (continuous_id.min continuous_const)
  have ch (t : ℝ) : clip t∈Icc a b:=⟨le_max_left ..,max_le ab (min_le_right ..)⟩
  have same {t : ℝ} (h : t∈Icc a b) : clip t=t:=by dsimp only [clip];rw [min_eq_left h.2,max_eq_right h.1]
  let S:=Icc a b ∩ {t | X (clip t)=Y (clip t)}
  have co : IsCompact S:=isCompact_Icc.inter_right (isClosed_eq (cx.comp_continuous cc ch) (cy.comp_continuous cc ch))
  have mem (t : ℝ) (ht : t∈Icc a b) : t∈S ↔ X t=Y t:=by
    change (t∈Icc a b ∧ X (clip t)=Y (clip t)) ↔ _
    rw [same ht];simp [ht]
  obtain ⟨c,hc⟩:=co.exists_isLeast ⟨s,(mem s hs).mpr eq⟩
  refine ⟨c,hc.1.1,fun t ht=>⟨fun h=>hc.2 ((mem t ht).mpr h),?_⟩⟩
  intro ct
  exact stay c hc.1.1 t ⟨ct,ht.2⟩ ((mem c hc.1.1).mp hc.1)
end KS.Stability
