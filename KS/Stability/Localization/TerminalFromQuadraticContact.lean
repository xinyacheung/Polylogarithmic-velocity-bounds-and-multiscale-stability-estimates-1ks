import KS.Stability.Localization.LateActionFromJointHeight
import KS.Stability.Localization.TerminalTargetFromJointHeight
import KS.Stability.Localization.LateHeightFromContact
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace KS.Stability
set_option maxHeartbeats 1400000
/-- The only remaining limiting comparison is the displayed quadratic lower
contact. The common physical subsequence, upper action, limit slope and
terminal mass all refer to the same centered rectangle and target. -/
theorem local_terminal_from_quadratic_contact (M : ℝ) (mp : 0≤M) :
    ∃ c : ℝ,0<c ∧ c≤1/32 ∧ ∀ d : ℝ,0<d → d<1 →
    ∀ (φ : ℕ→H1) (realφ : ∀ n,star (h1ToL2 (φ n))=h1ToL2 (φ n))
      (p epoch x₀ r L : ℕ→ℝ), (∀ n,0<L n) →
    (∀ n t,t∈Icc (-1:ℝ) 0 → 0<epoch n+(r n)^4*(L n*t)) →
    (∀ n,|((L n)^3)⁻¹|≤1) → (∀ n,|(r n)^2/L n|≤1) →
    Tendsto (fun n => ((L n)^3)⁻¹) atTop (𝓝 0) → Tendsto (fun n => (r n)^2/L n) atTop (𝓝 0) →
    (∀ᶠ n in atTop,let l := 2*(c*d^5)
      1≤l*L n ∧ ((r n)^2/(l*L n))^2≤4*((l*L n)^3)⁻¹) →
    let U := fun n => finiteProtectedHLSlowVelocity (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    let H := fun n => finiteProtectedHLSlowHeight (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    let μ := (volume.restrict (Ioc (-1:ℝ) 0)).prod (volume.restrict (Ioc (-(1/2):ℝ) (1/2)))
    let Z := Icc (-1:ℝ) 0 × Icc (-(1/2):ℝ) (1/2)
    (∀ n t,t∈Icc (-1:ℝ) 0 → (∫ y in (-1:ℝ)..1,(U n t y)^2)≤M) →
    (∀ ε : ℝ,0<ε → ∃ l : ℝ,0<l ∧ 2*l<1/2 ∧ ∀ᶠ n in atTop,∀ h∈Icc l (2*l),
      (∫ t in (-1:ℝ)..0,∫ x in (-(1/2):ℝ)..1/2,(U n t (x+h)-U n t x)^4)≤ε^4/2) →
    ∃ (F : Z →ᵇ ℝ) (w : Lp ℝ 4 μ) (sub : ℕ→ℕ),StrictMono sub ∧
      TendstoUniformly (fun n (z:Z) => H (sub n) z.1.val z.2.val-H (sub n) (-1) 0) F atTop ∧
      Tendsto (fun n => ∫ z,(U (sub n) z.1 z.2-w z)^4 ∂μ) atTop (𝓝 0) ∧
    let G := fun z : ℝ×ℝ => F (projIcc (-1) 0 (by norm_num) z.1,projIcc (-(1/2):ℝ) (1/2) (by norm_num) z.2)
    (∀ t∈Icc (-1/4:ℝ) 0,∀ x∈Icc (-1/8:ℝ) (1/8),∀ T<t,∀ ε>0,∀ z∈Ioo (-3/4:ℝ) T ×ˢ Ioo (-1/4:ℝ) (1/4),∀ K : ℝ,
      let ψ := fun a b : ℝ => K-((b-x)^2/2+ε)/(t-a)
      (∀ w∈Icc (-3/4:ℝ) T ×ˢ Icc (-1/4:ℝ) (1/4),ψ w.1 w.2≤G w) → ψ z.1 z.2=G z →
      ∀ V P : ℝ,HasDerivAt (fun a => ψ a z.2) V z.1 → HasDerivAt (ψ z.1) P z.2 → 0≤V+P^2/2) →
    ∀ᶠ n in atTop,(∫ x in -(c*d^5)..c*d^5,(U (sub n) 0 x)^2)≤d^5 := by
  obtain ⟨O,op,compact⟩ := local_joint_height_velocity_compactness M mp
  obtain ⟨B,bp,slope⟩ := local_late_height_from_contact O op.le
  obtain ⟨c,cp,c32,terminal⟩ := local_terminal_target_from_joint_height B bp.le
  refine ⟨c,cp,c32,?_⟩
  intro d dp d1 φ realφ p epoch x₀ r L lp pos ncap ecap nv et fee U H μ Z mass inc
  obtain ⟨F,w,sub,sm,cap,hc,conv⟩ := compact φ realφ p epoch x₀ r L (-1) 0 (by norm_num) (by norm_num) lp pos ncap ecap mass inc
  refine ⟨F,w,sub,sm,hc,conv,?_⟩
  intro G contact
  let g := fun n => H (sub n) (-1) 0
  have Hlim (t : ℝ) (ht : t∈Icc (-1:ℝ) 0) (x : ℝ) (hx : x∈Icc (-(1/2):ℝ) (1/2)) :
      Tendsto (fun n => H (sub n) t x-g n) atTop (𝓝 (G (t,x))) := by
    simpa only [g,G,projIcc_of_mem (by norm_num) ht,projIcc_of_mem (by norm_num) hx] using hc.tendsto_at ((⟨t,ht⟩,⟨x,hx⟩):Z)
  have C : Continuous G := F.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd))
  have dom := local_late_action_from_joint_height (φ ∘ sub) (fun n => realφ _) (p ∘ sub) (epoch ∘ sub) (x₀ ∘ sub) (r ∘ sub) (L ∘ sub) M mp
    (fun n => lp _) (fun n => pos _ (-1) ⟨le_rfl,by norm_num⟩) (nv.comp sm.tendsto_atTop) (et.comp sm.tendsto_atTop) G g (fun n => mass _) Hlim
  have lip (t : ℝ) (ht : t∈Icc (-1/4:ℝ) 0) := slope G t (by simpa only [neg_div] using ht.1) ht.2 C.continuousOn (fun z _ => cap _) (by simpa only [neg_div] using dom t ht) (by simpa only [neg_div] using contact t ht)
  exact terminal d dp d1 (φ ∘ sub) (fun n => realφ _) (p ∘ sub) (epoch ∘ sub) (x₀ ∘ sub) (r ∘ sub) (L ∘ sub)
    (-1) 0 (by norm_num) (by norm_num) (by norm_num) (fun n => lp _) (fun n => pos _) (sm.tendsto_atTop.eventually fee) F w g hc conv (by simpa only [neg_div,G] using lip)
end KS.Stability
