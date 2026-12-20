import KS.Stability.Ritz.ProjectorMesh
import KS.Stability.Ritz.HalflineKernelData
open Set MeasureTheory Filter
namespace KS.Stability
/-- A true finite-support complement has zero primitive beyond the last
retained cell. Consequently the global L² cost is the same h/2 estimate
as on its literal grid, while the second primitive is allowed to persist. -/
theorem shock_ritz_compact_complement (g : ℝ→ℝ) (N : ℕ) {h : ℝ} (hp : 0<h)
    (_gm : Measurable g) (gi : MemLp g 2 ritzHalfMeasure)
    (loc : ∀ x≥0,IntervalIntegrable g volume 0 x) :
    let L:=(N:ℝ)*h
    let G:=fun s=>∫ x in (0:ℝ)..s,g x
    (∀ x>L,g x=0) → (∀ i<N,(∫ s in (i:ℝ)*h..((i:ℝ)+1)*h,g s)=0) →
    (∀ x≥L,G x=0) ∧ MemLp G 2 ritzHalfMeasure ∧
    (∫ x,(G x)^2 ∂ritzHalfMeasure)≤(h/2)^2*(∫ x,(g x)^2 ∂ritzHalfMeasure):=by
  intro L G off zero
  have lp : 0≤L:=by dsimp only [L];positivity
  have i2 (x : ℝ) (xp : 0≤x) : IntervalIntegrable (fun s=>(g s)^2) volume 0 x:=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le xp).mpr ((show IntegrableOn (fun s=>(g s)^2) (Ioi 0) volume from gi.integrable_sq).mono_set (show Ioc (0:ℝ) x⊆Ioi 0 from fun _ z=>z.1))
  have mesh:=shock_ritz_projector_mesh g N hp (loc L lp) (i2 L lp) zero
  have right:=mesh.1 N le_rfl
  change G L=0 at right
  have cutoff (x : ℝ) (hx : L≤x) : G x=0:=by
    have piece : IntervalIntegrable g volume L x:=(loc x (lp.trans hx)).mono_set (by rw [uIcc_of_le hx,uIcc_of_le (lp.trans hx)];exact Icc_subset_Icc lp le_rfl)
    rw [show G x=G L+∫ s in L..x,g s from (intervalIntegral.integral_add_adjacent_intervals (loc L lp) piece).symm,right,zero_add,intervalIntegral.integral_of_le hx]
    apply setIntegral_eq_zero_of_forall_eq_zero;intro s hs;exact off s hs.1
  let μ:=ritzHalfMeasure
  have finite (f : ℝ→ℝ) (hf : ∀ x>L,f x=0) :
      (∫ x,f x ∂μ)=∫ x in (0:ℝ)..L,f x:=by
    have keep : ∀ x∈(Iic L)ᶜ,f x=0:=fun _ hx=>hf _ (lt_of_not_ge hx)
    dsimp only [μ]
    rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Iic L) keep,ritzHalfMeasure,
      Measure.restrict_restrict measurableSet_Iic,inter_comm (Iic L) (Ioi 0),Ioi_inter_Iic,intervalIntegral.integral_of_le lp]
  have cG : ContinuousOn G (uIcc 0 L):=intervalIntegral.continuousOn_primitive_interval' (loc _ lp) left_mem_uIcc
  have eq : G=ᵐ[μ] (Ioc 0 L).indicator G:=by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with x hx
    by_cases h:x≤L
    · exact (indicator_of_mem (show x∈Ioc 0 L from ⟨hx,h⟩) G).symm
    · rw [indicator_of_notMem (show x∉Ioc 0 L from fun m=>h m.2),cutoff x (le_of_not_ge h)]
  have gfi : MemLp G 2 (volume.restrict (Ioc 0 L)):=by
    have M : AEStronglyMeasurable G (volume.restrict (Ioc 0 L)):=(cG.mono (show Ioc 0 L⊆uIcc 0 L by rw [uIcc_of_le lp];exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc
    apply (memLp_two_iff_integrable_sq M).mpr
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le lp).mp ((cG.pow 2).intervalIntegrable)
  have Gmem : MemLp G 2 μ:=by
    apply MemLp.ae_eq eq.symm
    apply (memLp_indicator_iff_restrict (μ:=μ) measurableSet_Ioc.nullMeasurableSet).mpr
    dsimp only [μ,ritzHalfMeasure]
    rwa [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr (show Ioc (0:ℝ) L⊆Ioi 0 from fun _ z=>z.1)]
  refine ⟨cutoff,Gmem,?_⟩
  rw [finite _ (by intro x hx;rw [cutoff x hx.le];norm_num),finite _ (by intro x hx;rw [off x hx];norm_num)]
  exact mesh.2
end KS.Stability
