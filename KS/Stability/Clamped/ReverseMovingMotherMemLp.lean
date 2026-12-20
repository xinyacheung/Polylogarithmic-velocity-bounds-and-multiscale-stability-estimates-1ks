import KS.Stability.Clamped.ReverseMovingReceiver
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {T : ℝ≥0}

theorem time_continuous_scalar_memLp (c : C(TimeInterval T,ℝ))
    (f : ℝ → ℝ) (hf : MemLp f 2 (timeMeasure T)) :
    MemLp (fun r => c (projIcc 0 T.val T.property r)*f r) 2 (timeMeasure T) := by
  apply hf.of_le_mul ((c.continuous.comp continuous_projIcc).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [] with r
  change ‖c (projIcc 0 T.val T.property r)*f r‖≤‖c‖*‖f r‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (c.norm_coe_le_norm _) (norm_nonneg _)

theorem time_moving_mother_memLp (a₁ a₂ β d : C(TimeInterval T,ℝ))
    (hd : ∀ t,0<d t) (k : ℝ) (p dp z : ℝ → CellL2)
    (hp : MemLp p 2 (timeMeasure T)) (hdp : MemLp dp 2 (timeMeasure T))
    (hz : MemLp z 2 (timeMeasure T)) :
    let θ : ℝ → TimeInterval T := projIcc 0 T.val T.property
    MemLp (fun r => motherJetNorm
      (normalizedAffineTilt (β (θ r)) (-(a₁ (θ r))))
      (normalizedAffineTilt (-(β (θ r))) (-(a₂ (θ r))))
      (d (θ r)) k (p r) (dp r) (z r)) 2 (timeMeasure T) := by
  intro θ
  let q (a b : C(TimeInterval T,ℝ)) : C(TimeInterval T,CellCoeffs) :=
    ⟨fun t => ⟨fun y => Real.exp (a t+b t*y.val),by fun_prop⟩,by
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun z : TimeInterval T × Icc (0:ℝ) 1 => Real.exp (a z.1+b z.1*z.2.val))
      fun_prop⟩
  have ident (a b : C(TimeInterval T,ℝ)) (t : TimeInterval T) (x : CellL2) :
      cellMulC ⟨fun y => Real.exp (normalizedAffineTilt (b t) (-(a t)) y),
        Real.continuous_exp.comp (normalizedAffineTilt (b t) (-(a t))).continuous⟩ x =
        cellMultiplication (q a b t) x := by
    change cellMultiplier ⟨fun y => Real.exp (b t*y.val- -(a t)),by fun_prop⟩ x = cellMultiplier (q a b t) x
    apply congrArg (fun c : CellCoeffs => cellMultiplier c x)
    ext y
    change Real.exp (b t*y.val- -(a t))=Real.exp (a t+b t*y.val)
    congr 1
    ring
  have ident₂ (t : TimeInterval T) (x : CellL2) :
      cellMulC ⟨fun y => Real.exp (normalizedAffineTilt (-(β t)) (-(a₂ t)) y),
        Real.continuous_exp.comp (normalizedAffineTilt (-(β t)) (-(a₂ t))).continuous⟩ x =
        cellMultiplication (q a₂ (-β) t) x := by
    simpa only [ContinuousMap.neg_apply] using ident a₂ (-β) t x
  have hh (f : ℝ → CellL2) (hf : MemLp f 2 (timeMeasure T)) :
      MemLp (fun r => ‖cellMultiplication (q a₁ β (θ r)) (f r)‖+
        ‖cellMultiplication (q a₂ (-β) (θ r)) (f r)‖) 2 (timeMeasure T) :=
    (time_multiplier_memLp (q a₁ β) f hf).norm.add
      (time_multiplier_memLp (q a₂ (-β)) f hf).norm
  let c₁ : C(TimeInterval T,ℝ) := ⟨fun t => (d t)⁻¹,d.continuous.inv₀ (fun t => (hd t).ne')⟩
  let c₂ : C(TimeInterval T,ℝ) := c₁^2
  have H := (((hh p hp).const_mul (k^2)).add
    (time_continuous_scalar_memLp c₁ _ (hh dp hdp))).add
      (time_continuous_scalar_memLp c₂ _ (hh z hz))
  convert H using 1
  funext r
  dsimp only [motherJetNorm,twoTiltNorm]
  rw [ident a₁ β,ident₂,ident a₁ β,ident₂,ident a₁ β,ident₂]
  have hc₁ : c₁ (projIcc 0 T.val T.property r)=(d (θ r))⁻¹ := rfl
  have hc₂ : c₂ (projIcc 0 T.val T.property r)=(d (θ r))⁻¹^2 := rfl
  simp only [Pi.add_apply]
  rw [hc₁,hc₂]
  simp only [div_eq_mul_inv,inv_pow]
  ring

theorem reverse_physical_moving_mother_memLp
    {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {s : ℝ}
    {l d : C(TimeInterval T,ℝ)} {v e M : ℝ} {f : CellL2}
    (W : ReverseClampedEvolution φ hφ s l d v e M f)
    (hd : ∀ t,0<d t) (A₁ A₂ B C D k : ℝ) :
    let θ : ℝ → TimeInterval T := projIcc 0 T.val T.property
    let Z := timeReflection T.val (timeExtend W.ageCurvature)
    MemLp (fun r =>
      let a := timeReverse T (θ r)
      motherJetNorm (normalizedAffineTilt (C+D*a.val) (-(A₁+B*a.val)))
        (normalizedAffineTilt (-(C+D*a.val)) (-(A₂-B*a.val)))
        (d (θ r)) k (W.physicalPath (θ r)) (cellVolterra (Z r)) (Z r))
      2 (timeMeasure T) := by
  intro θ Z
  let a₁ : C(TimeInterval T,ℝ) := ⟨fun t => A₁+B*(timeReverse T t).val,by fun_prop⟩
  let a₂ : C(TimeInterval T,ℝ) := ⟨fun t => A₂-B*(timeReverse T t).val,by fun_prop⟩
  let β : C(TimeInterval T,ℝ) := ⟨fun t => C+D*(timeReverse T t).val,by fun_prop⟩
  have hz := reverse_physical_curvature_memLp W
  exact time_moving_mother_memLp a₁ a₂ β d hd k
    (fun r => W.physicalPath (θ r)) (fun r => cellVolterra (Z r)) Z
    (reverse_physical_path_memLp W) (time_volterra_memLp _ hz) hz

end KS.Stability
