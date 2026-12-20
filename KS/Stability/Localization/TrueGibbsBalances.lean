import KS.Stability.Localization.PhysicalCommonSmoothing
import KS.Stability.Localization.PhysicalGibbsWeights
import KS.Stability.Localization.PhysicalGibbsPairAssembly
import KS.Stability.Localization.GibbsActualTestCurrents
import KS.Stability.Estimates.TerminalParentGibbsIntegrable
open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology ContDiff
namespace KS.Stability
/-- The canonical pair of Gibbs balances, obtained directly from the
true common height/velocity sequence and its physical shift estimate. -/
theorem local_true_gibbs_balances (φ : ℕ→H1) (realφ : ∀ n,star (h1ToL2 (φ n))=h1ToL2 (φ n))
    (p epoch x₀ r L σ : ℕ→ℝ) (a b M D A O : ℝ) (ab : a≤b) (short : b-a≤1) (mp : 0≤M) (dp : 0≤D)
    (lp : ∀ n,0<L n) (hs : ∀ n,0<σ n) (sq : ∀ n,((L n)^3)⁻¹=(σ n)^2)
    (pos : ∀ n t,t∈Icc a b → 0<epoch n+(r n)^4*(L n*t))
    (sn : Tendsto σ atTop (𝓝 0)) (ratio : Tendsto (fun n => ((r n)^2/L n)/σ n) atTop (𝓝 0)) :
    let U := fun n => finiteProtectedHLSlowVelocity (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    let H := fun n => finiteProtectedHLSlowHeight (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    let μ := (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (-(1/2):ℝ) (1/2)))
    let R := Icc a b ×ˢ Icc (-(1/2):ℝ) (1/2)
    (∀ n t,t∈Icc a b → (∫ y in (-1:ℝ)..1,(U n t y)^2)≤M) →
    (∀ n,(∫ t in a..b,∫ y in (-1:ℝ)..1,(U n t y)^2+((L n)^3)⁻¹*(iteratedDeriv 2 (U n t) y)^2)≤A) →
    (∀ n h,h∈Icc (0:ℝ) (1/8) → (∫ t in a..b,∫ x in (-(1/2):ℝ)..1/2,(U n t (x+h)-U n t x)^4)≤D*Real.sqrt h) →
    (∀ n,∀ z∈R,|H n z.1 z.2-H n a 0|≤O) →
    ∀ (F : ℝ×ℝ→ℝ) (w : Lp ℝ 4 μ),ContinuousOn F R →
    (∀ z∈R,Tendsto (fun n => H n z.1 z.2-H n a 0) atTop (𝓝 (F z))) →
    Tendsto (fun n => ∫ z,(U n z.1 z.2-w z)^4 ∂μ) atTop (𝓝 0) →
    TerminalGibbsBalances a b (-(1/2)) (1/2) F (fun t c => w (t,c)) := by
  intro U H μ R mass energy shifts osc F w fc lim strong
  have vn : Tendsto (fun n => ((L n)^3)⁻¹) atTop (𝓝 0) := by simpa only [sq,zero_pow (by decide : 2≠0)] using sn.pow 2
  have en : Tendsto (fun n => (r n)^2/L n) atTop (𝓝 0) := by
    have V := ratio.mul sn
    simpa only [div_mul_cancel₀ _ (hs _).ne',zero_mul] using V
  obtain ⟨s,k,π,N,T,sn',Nn,rows,ct,xi,ti,xc,tc⟩ :=
    local_physical_common_smoothing φ realφ p epoch x₀ r L a b M D ab mp dp lp pos vn en mass shifts w strong
  let (j : ℕ) := (rows j).2.2.1
  have sm (j : ℕ) : 2*s j<1/2 := lt_of_le_of_lt (rows j).2.1 (by norm_num)
  have ck (j : ℕ) := (rows j).2.2.2.1
  have supp (j : ℕ) := (rows j).2.2.2.2.1
  have ps (j : ℕ) := (rows j).2.2.2.2.2.1
  have den (j : ℕ) := (rows j).2.2.2.2.2.2
  let S := fun j (z : ℝ×ℝ) => ∫ h,H (N j) z.1 (z.2+h) ∂π j
  let X := fun j (z : ℝ×ℝ) => ∫ h,U (N j) z.1 (z.2+h) ∂π j
  have cs (j : ℕ) : ContinuousOn (S j) R := local_physical_smooth_height_continuity (φ (N j)) (realφ _) (p _) (epoch _) (x₀ _) (r _) (L _) a b ab (pos _) _ _ _ (rows j).1 (sm j) (ck j).continuous (supp j) (den j)
  have cx (j : ℕ) : ContinuousOn (X j) R := by
    have slots := local_physical_smooth_space_slots (φ (N j)) (realφ (N j)) (p (N j)) (epoch (N j)) (x₀ (N j)) (r (N j)) (L (N j)) a b ab (lp (N j)) (pos (N j)) (k j) (π j) (s j) (rows j).1 (sm j) (ck j).continuous (supp j) (ps j) (den j)
    simpa only [X,Function.uncurry_def,iteratedDeriv_zero] using slots.1 0 (by decide)
  have meas {g : ℝ×ℝ→ℝ} (cg : ContinuousOn g R) : AEStronglyMeasurable g μ := by
    dsimp only [μ]; rw [Measure.prod_restrict]
    exact ((cg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).aestronglyMeasurable
  apply actual_terminal_gibbs_balances_of_currents a b (-(1/2)) (1/2) F (fun z => w z) fc (Lp.memLp w)
  intro μ' p₀ ψ χ cψ cχ cut nn τ tp W v B q d e bulk ent D' J'
  let Wj := fun j z => Real.exp ((ψ z-(S j z-H (N j) a 0))/τ)
  obtain ⟨P,cp⟩ := (show IsCompact R from isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn cψ.continuous.continuousOn
  have weights := local_physical_gibbs_weights (φ ∘ N) (fun n => realφ (N n)) (p ∘ N) (epoch ∘ N) (x₀ ∘ N) (r ∘ N) (L ∘ N) s a b M O P τ tp
    (fun n => lp (N n)) (fun n => pos (N n)) k π (fun j => (rows j).1) (fun j => (rows j).2.1) sn' supp ps den F ψ
    (fun j => mass (N j)) (fun j => osc (N j)) (fun z hz => (le_abs_self _).trans (cp z hz)) (fun z hz => (lim z hz).comp Nn)
  let tErr := fun j (z : ℝ×ℝ) => T j z.1 z.2+(w z)^2/2
  let xErr := fun j (z : ℝ×ℝ) => X j z-w z
  have ws : AEStronglyMeasurable (fun z => (w z)^2/2) μ := by
    simpa only [div_eq_mul_inv,Pi.pow_apply] using ((Lp.memLp w).aestronglyMeasurable.pow 2).mul_const (2:ℝ)⁻¹
  have em (j : ℕ) : AEStronglyMeasurable (tErr j) μ ∧ AEStronglyMeasurable (xErr j) μ :=
    ⟨(meas (ct j).1).add ws,(meas (cx j)).sub (Lp.memLp w).aestronglyMeasurable⟩
  have direction (f : ℝ×ℝ →L[ℝ] ℝ) : f (1,p₀)=f (1,0)+p₀*f (0,1) := by
    rw [show ((1,p₀):ℝ×ℝ)=(1,0)+p₀ • (0,1) by ext <;> simp,map_add,map_smul,smul_eq_mul]
  have bal (j : ℕ) := local_gibbs_actual_test_currents φ realφ p epoch x₀ r L σ a b A ab short lp hs sq pos sn ratio energy w strong (N j) (k j) (π j) (s j) (rows j).1 (sm j) (ck j) (supp j) (ps j) (den j)
    (Function.uncurry (T j)) (ct j).1 (ct j).2 τ p₀ tp χ ψ cχ cψ cut nn
  have out := local_physical_gibbs_pair_assembly a b (-(1/2)) (1/2) ab (by norm_num) p₀ τ F χ ψ cχ cψ Wj tErr xErr
    (Real.exp ((P+O+Real.sqrt M)/τ)) (Real.exp_pos _).le fc (fun j => Real.continuous_exp.comp_continuousOn ((cψ.continuous.continuousOn.sub ((cs j).sub continuousOn_const)).div_const τ))
    (fun j z hz => by rw [abs_of_pos (Real.exp_pos _)]; exact (weights z hz).1 j) (fun z hz => (weights z hz).2)
    w em ti xi tc xc (fun j => by simpa only [direction,Wj,S,H,U,tErr,xErr,X,Function.uncurry_def] using bal j)
  have swap (z : ℝ×ℝ) (g : ℝ) : χ z*Real.exp ((ψ z-F z)/τ)*g=Real.exp ((ψ z-F z)/τ)*(χ z*g) := by ring
  simpa only [bulk,ent,D',J',W,v,B,q,d,e,swap,μ'] using out

end KS.Stability
