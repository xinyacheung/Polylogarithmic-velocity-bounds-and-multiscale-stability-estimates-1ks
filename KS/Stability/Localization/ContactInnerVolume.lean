import KS.Stability.Localization.ContactFromGibbsBalances
open Set MeasureTheory Filter
open scoped Topology
namespace KS.Stability
/-- A strict local contact genuinely supplies positive physical Gibbs
mass. Choose an interior rectangle after fixing the exterior height gap. -/
theorem local_contact_inner_volume (a b l h : ℝ) (z : ℝ×ℝ) (F : ℝ×ℝ→ℝ)
    (ρ gap : ℝ) (rp : 0<ρ) (gp : 0<gap) (hz : z∈Ioo a b ×ˢ Ioo l h)
    (cf : ContinuousAt F z) (zero : F z=0) :
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc l h))
    ∃ B : Set (ℝ×ℝ),MeasurableSet B ∧ 0<μ.real B ∧
      ∀ y∈B,dist y z<ρ ∧ -gap≤F y := by
  intro μ
  have E : ∀ᶠ y in 𝓝 z,-gap<F y := cf.tendsto.eventually_const_lt (by rw [zero]; linarith)
  have U : Ioo a b ×ˢ Ioo l h∈𝓝 z := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz
  obtain ⟨r,rr,small⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem U (Filter.inter_mem (Metric.ball_mem_nhds z rp) E))
  let t := z.1
  let x := z.2
  let B := Ioc t (t+r/2) ×ˢ Ioc x (x+r/2)
  have near (y : ℝ×ℝ) (hy : y∈B) : y∈Metric.ball z r := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    exact ⟨abs_lt.mpr ⟨by linarith only [hy.1.1,rr],by linarith only [hy.1.2,rr]⟩,
      abs_lt.mpr ⟨by linarith only [hy.2.1,rr],by linarith only [hy.2.2,rr]⟩⟩
  have mid : (t+r/2,x+r/2)∈B := ⟨⟨by linarith only [rr],le_rfl⟩,⟨by linarith only [rr],le_rfl⟩⟩
  have far := (small (near _ mid)).1
  have st : Ioc t (t+r/2)⊆Ioc a b := fun y hy => ⟨hz.1.1.trans hy.1,hy.2.trans far.1.2.le⟩
  have sx : Ioc x (x+r/2)⊆Ioc l h := fun y hy => ⟨hz.2.1.trans hy.1,hy.2.trans far.2.2.le⟩
  refine ⟨B,measurableSet_Ioc.prod measurableSet_Ioc,?_,fun y hy => ⟨(small (near y hy)).2.1,(small (near y hy)).2.2.le⟩⟩
  dsimp only [μ,B,Measure.real]
  rw [Measure.prod_prod,Measure.restrict_apply measurableSet_Ioc,Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr st,inter_eq_left.mpr sx,Real.volume_Ioc,Real.volume_Ioc,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith only [rr]),ENNReal.toReal_ofReal (by linarith only [rr])]
  exact mul_pos (by linarith only [rr]) (by linarith only [rr])
end KS.Stability