import KS.Stability.Estimates.WeakTestDensityLimit
import KS.Stability.Estimates.StoppedActualOpenFeet
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
theorem reverse_actual_foot_measurable {φ : H1} {hφ} (j : PhysicalFiniteHeightLayer φ hφ) :
    Measurable j.ownFootError := by
  let f := j.finiteGap
  obtain ⟨_,hl,hr⟩ := finiteClippedEnvelopeRays_measurable
    (physicalKSGalileanHeight φ hφ j.speed j.epoch) j.hab j.huv j.hAge j.timeLip j.spaceLip
  let L := fun z : ℝ × ℝ => z.2-gapRayLength f (-1) z
  let R := fun z : ℝ × ℝ => z.2+gapRayLength f 1 z
  have hL : Measurable L := measurable_snd.sub hl
  have hR : Measurable R := measurable_snd.add hr
  have hW := (measurable_snd.sub hL).div (hR.sub hL)
  have he := physicalKSGalileanLinearError_measurable φ hφ j.speed j.epoch
  exact ((measurable_const.sub hW).mul (he.comp (measurable_fst.prodMk hL))).add
    (hW.mul (he.comp (measurable_fst.prodMk hR)))
private theorem stopped_foot_meas {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (t : ℝ) (x : ℝ → ℝ) (xC : Continuous x) (allFeet : Bool) :
    Measurable (fun y : ℝ => ∑ i,if allFeet=true ∨ (j i).bareObservation 0 0 t (x y)≠0 then
      (j i).θ/2*|(j i).ownFootError (t,x y-(j i).speed*(t-(j i).epoch))| else 0) := by
  apply Finset.measurable_sum
  intro i _
  have hm : MeasurableSet {y : ℝ | (j i).bareObservation 0 0 t (x y)≠0} :=
    (measurableSet_eq_fun (((j i).bareObservation_continuous 0 0).comp (continuous_const.prodMk xC)).measurable measurable_const).compl
  have hm' : MeasurableSet {y : ℝ | allFeet=true ∨ (j i).bareObservation 0 0 t (x y)≠0} := by
    cases allFeet
    · simpa only [Bool.false_eq_true,false_or] using hm
    · simp
  have point : Measurable (fun y : ℝ => (t,x y-(j i).speed*(t-(j i).epoch))) :=
    measurable_const.prodMk (xC.measurable.sub measurable_const)
  have foot := (reverse_actual_foot_measurable (j i)).comp point
  exact Measurable.ite hm' (measurable_const.mul (continuous_abs.measurable.comp foot)) measurable_const
private theorem integrate_foot_charge (F q : ℝ → ℝ) (P : CellL2) (A : ℝ)
    (fm : Measurable F) (qC : Continuous q) (qp : ∀ y,0≤q y)
    (bound : ∀ᵐ y ∂cellMeasure,‖F y‖≤A) :
    Integrable (fun y => F y*(q y*(P y*P y))) cellMeasure ∧
    (∫ y,F y*(q y*(P y*P y)) ∂cellMeasure)≤A*roughCellPair q P P := by
  have yc : ∀ᵐ y ∂cellMeasure,y∈Icc (0:ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ h => ⟨h.1.le,h.2⟩)
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0:ℝ) 1) qC.continuousOn
  have ip : Integrable (fun y => P y*P y) cellMeasure := by simpa only [←sq] using (Lp.memLp P).integrable_sq
  have iq := ip.bdd_mul qC.aestronglyMeasurable (yc.mono (fun y hy => hN y hy))
  have iF := iq.bdd_mul fm.aestronglyMeasurable bound
  refine ⟨iF,?_⟩
  unfold roughCellPair
  rw [←integral_const_mul]
  apply integral_mono_ae iF (iq.const_mul A)
  filter_upwards [bound] with y hb
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hb) (mul_nonneg (qp y) (mul_self_nonneg _))
private theorem reverse_weight_continuous {n : ℕ} {φ : H1} {hφ}
    (j : Fin n → PhysicalFiniteHeightLayer φ hφ) (t : ℝ) (x : ℝ → ℝ) (xC : Continuous x) :
    Continuous (fun y : ℝ => Real.exp (2*∑ i,(j i).observe 0 0 (x y) t)) := by
  let Z := fun i (z : ℝ × ℝ) => (j i).observe 0 0 z.2 z.1
  have jo (i : Fin n) : Continuous (Z i) := (j i).observe_joint_continuous 0 0
  have J := continuous_finsetSum (f := Z) Finset.univ (fun i _ => jo i)
  have f : Continuous (fun y : ℝ => (t,x y)) := continuous_const.prodMk xC
  have J2 := J.comp f
  exact Real.continuous_exp.comp ((continuous_const (y := (2:ℝ))).mul J2)
set_option maxHeartbeats 160000 in
/-- The absolute open-foot charge is integrable against the exact reverse
energy weight and is paid once on the current cell, including degenerate contact. -/
theorem reverse_stopped_open_foot_integral {a g : ℝ} (ha : 0<a) (hg : 0<g ∧ g<1) :
    ∃ C m : ℝ,1≤C ∧ 1<m ∧ ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      (j : Fin (n+1) → PhysicalFiniteHeightLayer φ hφ)
      (t : ℝ) (x : ℝ → ℝ) (_xC : Continuous x) (P : CellL2) (K : ℝ) (allFeet : Bool),
      let coord := fun (i : Fin (n+1)) (y : ℝ) => x y-(j i).speed*(t-(j i).epoch)
      let active := fun (i : Fin (n+1)) (y : ℝ) => allFeet=true ∨ (j i).bareObservation 0 0 t (x y)≠0
      let F := fun y : ℝ => ∑ i,if allFeet=true ∨ (j i).bareObservation 0 0 t (x y)≠0 then
        (j i).θ/2*|(j i).ownFootError (t,coord i y)| else 0
      let q := fun y : ℝ => Real.exp (2*∑ i,(j i).observe 0 0 (x y) t)
      let V := scaleAmplitude V₀ g n
      1≤V₀ → m≤V → (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+a))) →
      (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) →
      (∀ y∈Icc (0:ℝ) 1,∀ i,active i y → ∃ pl pr,
        ProtectedActualFootPast φ hφ pl t ((j i).finiteLeft t (coord i y)+(j i).speed*(t-(j i).epoch)) K ∧
        ProtectedActualFootPast φ hφ pr t ((j i).finiteRight t (coord i y)+(j i).speed*(t-(j i).epoch)) K) →
      Integrable (fun y => F y*(q y*(P y*P y))) cellMeasure ∧
      (∫ y,F y*(q y*(P y*P y)) ∂cellMeasure)≤
        (C*K^2*V^(-2/3-a))*roughCellPair q P P := by
  obtain ⟨C,hC,H⟩ := finite_actual_foot_source_bound
  obtain ⟨m,hm,S⟩ := stopped_deep_curvature_budget ha hg
  refine ⟨C,m,hC,hm,?_⟩
  intro V₀ n φ hφ j t x xC P K allFeet coord active F q V h0 hV hθ hL feet
  have wt (i : Fin (n+1)) : 0≤(j i).θ := by
    rw [hθ]; exact Real.rpow_nonneg ((zero_lt_one.trans hm).le.trans
      (scaleAmplitude_prefix_ge h0 hg hV i.val (Nat.le_of_lt_succ i.isLt))) _
  have qC : Continuous q := reverse_weight_continuous j t x xC
  have fm : Measurable F := stopped_foot_meas j t x xC allFeet
  have yc : ∀ᵐ y ∂cellMeasure,y∈Icc (0:ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ h => ⟨h.1.le,h.2⟩)
  let A := C*K^2*V^(-2/3-a)
  have bound : ∀ᵐ y ∂cellMeasure,‖F y‖≤A := by
    filter_upwards [yc] with y hy
    have term (i : Fin (n+1)) : (if allFeet=true ∨ (j i).bareObservation 0 0 t (x y)≠0 then
        (j i).θ/2*|(j i).ownFootError (t,coord i y)| else 0)≤(j i).θ/2*(C*K^2) := by
      by_cases h : active i y
      · obtain ⟨pl,pr,hp,hq⟩ := feet y hy i h
        rw [ite_eq_left h]
        exact mul_le_mul_of_nonneg_left (H φ hφ (j i) t (coord i y) K pl pr hp hq) (div_nonneg (wt i) (by norm_num))
      · rw [ite_eq_right h]; exact mul_nonneg (div_nonneg (wt i) (by norm_num)) (mul_nonneg (zero_le_one.trans hC) (sq_nonneg K))
    have nonneg : 0≤F y := Finset.sum_nonneg (fun i _ => by split <;> first | exact le_rfl | exact mul_nonneg (div_nonneg (wt i) (by norm_num)) (abs_nonneg _))
    rw [Real.norm_eq_abs,abs_of_nonneg nonneg]
    have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ => term i)
    rw [←Finset.sum_mul,←Finset.sum_div] at b
    have mB := mul_le_mul_of_nonneg_right (S V₀ n φ hφ j h0 hV hθ hL).1 (mul_nonneg (zero_le_one.trans hC) (sq_nonneg K))
    change _≤C*K^2*V^(-2/3-a)
    change F y≤_ at b
    change (∑ i,(j i).θ)*(C*K^2)≤(2*V^(-2/3-a))*(C*K^2) at mB
    linarith only [b,mB]
  exact integrate_foot_charge F q P A fm qC (fun y => (Real.exp_pos _).le) bound

end KS.Stability
