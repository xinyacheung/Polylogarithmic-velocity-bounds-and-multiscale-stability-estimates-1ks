import KS.Stability.Clamped.GreenLinear
open Set MeasureTheory
namespace KS.Stability
noncomputable def wallExtendFun (l d : ℝ) (g : ℝ → ℝ) :=
  (Ioc l (l+d)).indicator (fun x => (Real.sqrt d)⁻¹*g ((x-l)/d))

theorem wall_extend_memLp (l d : ℝ) (g : C(ℝ,ℝ)) :
    MemLp (wallExtendFun l d g) 2 (volume : Measure ℝ) := by
  let I := Ioc l (l+d)
  let μ := (volume : Measure ℝ).restrict I
  let : IsFiniteMeasure μ := ⟨by simp [μ,I]⟩
  let F := fun x : ℝ => (Real.sqrt d)⁻¹*g ((x-l)/d)
  have hc : Continuous F := continuous_const.mul (g.continuous.comp ((continuous_id.sub continuous_const).div_const d))
  obtain ⟨K,hK⟩ := ((isCompact_Icc (a := l) (b := l+d)).image hc.norm).bddAbove
  apply (memLp_indicator_iff_restrict (measurableSet_Ioc.nullMeasurableSet)).mpr
  apply MemLp.of_bound (μ := μ) hc.aestronglyMeasurable K
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := l) (b := l+d))] with x hx
  exact hK (mem_image_of_mem _ (mem_Icc_of_Ioc hx))

theorem wall_integral_change (l d : ℝ) (hd : 0<d) (f : ℝ → ℝ) :
    (∫ x in l..(l+d),f ((x-l)/d))=d*∫ y in (0:ℝ)..1,f y := by
  have H := intervalIntegral.integral_comp_div_add (a := l) (b := l+d) f hd.ne' (-l/d)
  have arg (x : ℝ) : (x-l)/d=x/d+-l/d := by ring
  simpa only [arg,show l/d+-l/d=0 by ring,show (l+d)/d+-l/d=1 by field_simp; ring,smul_eq_mul] using H

theorem wall_extend_sq (l d : ℝ) (hd : 0<d) (g : C(ℝ,ℝ)) :
    (∫ x, (wallExtendFun l d g x)^2)=∫ y in (0:ℝ)..1,(g y)^2 := by
  let F := fun x : ℝ => (Real.sqrt d)⁻¹*g ((x-l)/d)
  have eqn (x : ℝ) : (wallExtendFun l d g x)^2=(Ioc l (l+d)).indicator (fun y => (F y)^2) x := by
    by_cases h : x ∈ Ioc l (l+d) <;> simp [wallExtendFun,h,F]
  simp_rw [eqn]
  rw [integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le (le_add_of_nonneg_right hd.le)]
  calc
    _ = (Real.sqrt d)⁻¹^2*(∫ x in l..(l+d),(g ((x-l)/d))^2) := by
      dsimp only [F]; simp_rw [mul_pow]; rw [intervalIntegral.integral_const_mul]
    _ = _ := by
      rw [wall_integral_change l d hd (fun y => (g y)^2),inv_pow,Real.sq_sqrt hd.le,← mul_assoc,inv_mul_cancel₀ hd.ne',one_mul]

/-- Pulling a mother test back to the child coordinates. The prefactor is
dc/(sqrt dc sqrt dm), equal to sqrt(dc)/sqrt(dm) at positive widths. -/
noncomputable def wallCrossTest (lc dc lm dm : ℝ) (g : C(ℝ,ℝ)) : C(ℝ,ℝ) :=
  ⟨fun y => (dc*(Real.sqrt dc)⁻¹*(Real.sqrt dm)⁻¹)*g ((lc+dc*y-lm)/dm),
    continuous_const.mul (g.continuous.comp
      ((continuous_const.add (continuous_const.mul continuous_id)).sub continuous_const |>.div_const dm))⟩

theorem wall_cross_factor (dc dm : ℝ) (hc : 0<dc) :
    dc*(Real.sqrt dc)⁻¹*(Real.sqrt dm)⁻¹=Real.sqrt dc/Real.sqrt dm := by
  have hs : Real.sqrt dc ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have H : dc*(Real.sqrt dc)⁻¹=Real.sqrt dc := by
    calc
      _ = (Real.sqrt dc)^2*(Real.sqrt dc)⁻¹ := by rw [Real.sq_sqrt hc.le]
      _ = _ := by field_simp
  rw [H,div_eq_mul_inv]

theorem wall_cross_test_derivative (lc dc lm dm : ℝ) (g dg : C(ℝ,ℝ))
    (hg : ∀ x, HasDerivAt g (dg x) x) (y : ℝ) :
    HasDerivAt (wallCrossTest lc dc lm dm g)
      (((dc/dm) • wallCrossTest lc dc lm dm dg) y) y := by
  have ha : HasDerivAt (fun y : ℝ => (lc+dc*y-lm)/dm) (dc/dm) y := by
    convert (((hasDerivAt_id y).const_mul dc).const_add lc |>.sub_const lm |>.div_const dm) using 1 <;> simp
  convert ((hg ((lc+dc*y-lm)/dm)).comp y ha).const_mul
    (dc*(Real.sqrt dc)⁻¹*(Real.sqrt dm)⁻¹) using 1
  · rfl
  · change (dc/dm)*((dc*(Real.sqrt dc)⁻¹*(Real.sqrt dm)⁻¹)*dg ((lc+dc*y-lm)/dm))=
      (dc*(Real.sqrt dc)⁻¹*(Real.sqrt dm)⁻¹)*(dg ((lc+dc*y-lm)/dm)*(dc/dm))
    ring

/-- Exact change of physical Lebesgue measure for nested walls, including
both square-root normalization factors. Endpoints may coincide. -/
theorem wall_nested_cross_integral (lc dc lm dm : ℝ) (hc : 0<dc)
    (hsub : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm)) (f g : C(ℝ,ℝ)) :
    (∫ x,wallExtendFun lc dc f x*wallExtendFun lm dm g x)=
      ∫ y in (0:ℝ)..1,f y*wallCrossTest lc dc lm dm g y := by
  let k := (Real.sqrt dc)⁻¹*(Real.sqrt dm)⁻¹
  let F := fun y => f y*g ((lc+dc*y-lm)/dm)
  have harg (x : ℝ) : (lc+dc*((x-lc)/dc)-lm)/dm=(x-lm)/dm := by
    congr 1
    field_simp [hc.ne']
    ring
  have he (x : ℝ) : wallExtendFun lc dc f x*wallExtendFun lm dm g x=
      (Ioc lc (lc+dc)).indicator (fun z => k*F ((z-lc)/dc)) x := by
    by_cases hx : x ∈ Ioc lc (lc+dc)
    · have hm := hsub hx
      simp only [wallExtendFun,indicator_of_mem hx,indicator_of_mem hm,F,k,harg]
      ring
    · simp [wallExtendFun,hx]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (le_add_of_nonneg_right hc.le),
    intervalIntegral.integral_const_mul,wall_integral_change lc dc hc F]
  change k*(dc*∫ y in (0:ℝ)..1,F y)=
    ∫ y in (0:ℝ)..1,f y*((dc*(Real.sqrt dc)⁻¹*(Real.sqrt dm)⁻¹)*g ((lc+dc*y-lm)/dm))
  have ht : (fun y => f y*((dc*(Real.sqrt dc)⁻¹*(Real.sqrt dm)⁻¹)*g ((lc+dc*y-lm)/dm)))=
      fun y => (k*dc)*F y := by
    funext y
    dsimp [k,F]
    ring
  rw [ht,intervalIntegral.integral_const_mul]
  ring


/-- A continuous zero-extension representative when the endpoint values
are zero. Clipping is used to make continuity explicit. -/
noncomputable def wallClampedC (f : C(ℝ,ℝ)) : C(ℝ,ℝ) :=
  ⟨fun x => f (projIcc 0 1 zero_le_one x).val,
    f.continuous.comp (continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one)))⟩

theorem wall_clamped_eq_indicator (f : C(ℝ,ℝ)) (h0 : f 0=0) (h1 : f 1=0) (x : ℝ) :
    wallClampedC f x=(Ioc (0:ℝ) 1).indicator (f : ℝ → ℝ) x := by
  by_cases hx : x ∈ Ioc (0:ℝ) 1
  · simp only [wallClampedC,ContinuousMap.coe_mk,
      projIcc_of_mem zero_le_one ⟨hx.1.le,hx.2⟩,indicator_of_mem hx]
  · rw [indicator_of_notMem hx]
    change f (projIcc 0 1 zero_le_one x).val=0
    by_cases h : x ≤ 0
    · rw [projIcc_of_le_left zero_le_one h]
      exact h0
    · have h' : 1 ≤ x := by
        have : ¬ x ≤ 1 := fun hh => hx ⟨lt_of_not_ge h,hh⟩
        exact (lt_of_not_ge this).le
      rw [projIcc_of_right_le zero_le_one h']
      exact h1

theorem wall_coordinate_mem (l d x : ℝ) (hd : 0<d) :
    (x-l)/d ∈ Ioc (0:ℝ) 1 ↔ x ∈ Ioc l (l+d) := by
  constructor
  · rintro ⟨h0,h1⟩
    have a : 0<x-l := by simpa only [zero_mul] using (lt_div_iff₀ hd).mp h0
    have b := (div_le_iff₀ hd).mp h1
    constructor <;> linarith
  · rintro ⟨h0,h1⟩
    constructor
    · exact div_pos (sub_pos.mpr h0) hd
    · apply (div_le_iff₀ hd).mpr
      linarith

/-- The mother's canonical continuous representative of a child function.
It has amplitude sqrt(dm/dc), whereas a pulled-back TEST has sqrt(dc/dm). -/
noncomputable def wallMotherC (lc dc lm dm : ℝ) (f : C(ℝ,ℝ)) : C(ℝ,ℝ) :=
  ⟨fun y => (Real.sqrt dm*(Real.sqrt dc)⁻¹)*wallClampedC f ((lm+dm*y-lc)/dc),
    continuous_const.mul ((wallClampedC f).continuous.comp
      ((continuous_const.add (continuous_const.mul continuous_id)).sub continuous_const |>.div_const dc))⟩

theorem wall_mother_physical_representative (lc dc lm dm : ℝ) (hc : 0<dc) (hm : 0<dm)
    (hsub : Ioc lc (lc+dc) ⊆ Ioc lm (lm+dm)) (f : C(ℝ,ℝ))
    (h0 : f 0=0) (h1 : f 1=0) (x : ℝ) :
    wallExtendFun lm dm (wallMotherC lc dc lm dm f) x=
      wallExtendFun lc dc f x := by
  have ha : (lm+dm*((x-lm)/dm)-lc)/dc=(x-lc)/dc := by
    congr 1
    field_simp [hm.ne']
    ring
  have hs : Real.sqrt dm ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
  by_cases hx : x ∈ Ioc lm (lm+dm)
  · rw [wallExtendFun,indicator_of_mem hx]
    change (Real.sqrt dm)⁻¹*((Real.sqrt dm*(Real.sqrt dc)⁻¹)*
      wallClampedC f ((lm+dm*((x-lm)/dm)-lc)/dc))=_
    rw [ha,wall_clamped_eq_indicator f h0 h1]
    by_cases hy : x ∈ Ioc lc (lc+dc)
    · have hz := (wall_coordinate_mem lc dc x hc).mpr hy
      simp only [indicator_of_mem hz,wallExtendFun,indicator_of_mem hy]
      field_simp
    · have hz : (x-lc)/dc ∉ Ioc (0:ℝ) 1 := fun h => hy ((wall_coordinate_mem lc dc x hc).mp h)
      simp [indicator_of_notMem hz,wallExtendFun,hy]
  · have hy : x ∉ Ioc lc (lc+dc) := fun h => hx (hsub h)
    simp [wallExtendFun,hx,hy]


/-- Untruncated affine forward test; used only when its child input already
vanishes off the child cell. This keeps C¹/C² test regularity explicit. -/
noncomputable def wallForwardC (lc dc lm dm : ℝ) : C(ℝ,ℝ) →ₗ[ℝ] C(ℝ,ℝ) where
  toFun f := ⟨fun y => (Real.sqrt dm*(Real.sqrt dc)⁻¹)*f ((lm+dm*y-lc)/dc),
    continuous_const.mul (f.continuous.comp
      ((continuous_const.add (continuous_const.mul continuous_id)).sub continuous_const |>.div_const dc))⟩
  map_add' f g := by ext y; simp only [ContinuousMap.add_apply,mul_add]; rfl
  map_smul' a f := by ext y; change _*(a*f _)=a*(_*f _); ring

theorem wall_mother_eq_forward (lc dc lm dm : ℝ) (f : C(ℝ,ℝ))
    (hz : ∀ x, x ∉ Ioo (0:ℝ) 1 → f x=0) :
    wallMotherC lc dc lm dm f=wallForwardC lc dc lm dm f := by
  have h0 := hz 0 (by simp)
  have h1 := hz 1 (by simp)
  ext y
  change _*wallClampedC f ((lm+dm*y-lc)/dc)=_*f ((lm+dm*y-lc)/dc)
  rw [wall_clamped_eq_indicator f h0 h1]
  by_cases h : (lm+dm*y-lc)/dc ∈ Ioc (0:ℝ) 1
  · rw [indicator_of_mem h]
  · have hh : (lm+dm*y-lc)/dc ∉ Ioo (0:ℝ) 1 := fun hh => h ⟨hh.1,hh.2.le⟩
    rw [indicator_of_notMem h,hz _ hh]

theorem wall_forward_test_derivative (lc dc lm dm : ℝ) (f df : C(ℝ,ℝ))
    (hf : ∀ x, HasDerivAt f (df x) x) (y : ℝ) :
    HasDerivAt (wallForwardC lc dc lm dm f)
      (((dm/dc) • wallForwardC lc dc lm dm df) y) y := by
  have ha : HasDerivAt (fun y : ℝ => (lm+dm*y-lc)/dc) (dm/dc) y := by
    convert (((hasDerivAt_id y).const_mul dm).const_add lm |>.sub_const lc |>.div_const dc) using 1 <;> simp
  convert ((hf ((lm+dm*y-lc)/dc)).comp y ha).const_mul
    (Real.sqrt dm*(Real.sqrt dc)⁻¹) using 1
  · rfl
  · change (dm/dc)*((Real.sqrt dm*(Real.sqrt dc)⁻¹)*df ((lm+dm*y-lc)/dc))=
      (Real.sqrt dm*(Real.sqrt dc)⁻¹)*(df ((lm+dm*y-lc)/dc)*(dm/dc))
    ring

end KS.Stability
