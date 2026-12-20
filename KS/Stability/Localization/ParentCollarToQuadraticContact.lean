import KS.Stability.Localization.TerminalFromQuadraticContact
import KS.Stability.Localization.RealCollarEnergyBudget
import KS.Stability.Localization.TerminalFixedSubscaleFees
open Set Filter MeasureTheory SchwartzMap
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace KS.Stability
set_option maxHeartbeats 1400000
/-- Actual prelimit collar to the terminal mass about its original center.
The shared strong limit has its bending budget on the larger box at every
selected index. The displayed lower contact is the remaining implication. -/
theorem local_parent_collar_to_quadratic_contact :
    ∃ C M c : ℝ,1≤C ∧ 1≤M ∧ 0<c ∧ c≤1/32 ∧ ∀ d : ℝ,0<d → d<1 →
    ∀ (φ : ℕ→H1) (realφ : ∀ n,star (h1ToL2 (φ n))=h1ToL2 (φ n)) (p epoch x₀ ρ B A : ℕ→ℝ),
    (∀ n,Real.exp 1≤B n) → (∀ n,1≤A n) → (∀ n,(ρ n)^2*(2*B n)^(3/4:ℝ)≤1) →
    Tendsto B atTop atTop → Tendsto (fun n => (ρ n)^2*(B n)^(3/4:ℝ)) atTop (𝓝 0) →
    let T := fun n => (B n)^(3/2:ℝ)
    let W := fun n => C*B n*(1+Real.log (2+A n+B n))
    let u := fun n => physicalKSNormalizedVelocity (φ n) (realφ n) (p n) (epoch n) (x₀ n) (ρ n)
    (∀ n t,t∈Icc (-(T n)) 0 → 0<epoch n+(ρ n)^4*t) →
    (∀ n t,t∈Icc (-(T n)) 0 → ∀ z,|z|≤W n → (∫ x in z-B n..z+B n,(u n t x)^2)≤1) →
    (∀ n t,t∈Icc (-(T n)) 0 → ∀ x,|x|≤W n → |u n t x|≤A n ∧ |iteratedDeriv 2 (u n t) x|≤A n) →
    let r := fun n => ρ n*(B n)^(1/6:ℝ)
    let L := fun n => (B n)^(5/6:ℝ)
    let U := fun n => finiteProtectedHLSlowVelocity (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    let H := fun n => finiteProtectedHLSlowHeight (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    let μ := (volume.restrict (Ioc (-1:ℝ) 0)).prod (volume.restrict (Ioc (-(1/2):ℝ) (1/2)))
    let Z := Icc (-1:ℝ) 0 × Icc (-(1/2):ℝ) (1/2)
    ∃ (F : Z →ᵇ ℝ) (w : Lp ℝ 4 μ) (sub : ℕ→ℕ),StrictMono sub ∧
      TendstoUniformly (fun n (z:Z) => H (sub n) z.1.val z.2.val-H (sub n) (-1) 0) F atTop ∧
      Tendsto (fun n => ∫ z,(U (sub n) z.1 z.2-w z)^4 ∂μ) atTop (𝓝 0) ∧
    (∀ n t,t∈Icc (-1:ℝ) 0 → 0<epoch (sub n)+(r (sub n))^4*(L (sub n)*t)) ∧
    (∀ n t,t∈Icc (-1:ℝ) 0 → (∫ x in (-1:ℝ)..1,(U (sub n) t x)^2)≤1) ∧
    (∀ n,(∫ t in (-1:ℝ)..0,∫ x in (-1:ℝ)..1,(U (sub n) t x)^2+((L (sub n))^3)⁻¹*(iteratedDeriv 2 (U (sub n) t) x)^2)≤1+M) ∧
    let G := fun z : ℝ×ℝ => F (projIcc (-1) 0 (by norm_num) z.1,projIcc (-(1/2):ℝ) (1/2) (by norm_num) z.2)
    (∀ t∈Icc (-1/4:ℝ) 0,∀ x∈Icc (-1/8:ℝ) (1/8),∀ T<t,∀ ε>0,∀ z∈Ioo (-3/4:ℝ) T ×ˢ Ioo (-1/4:ℝ) (1/4),∀ K : ℝ,
      let ψ := fun a b : ℝ => K-((b-x)^2/2+ε)/(t-a)
      (∀ w∈Icc (-3/4:ℝ) T ×ˢ Icc (-1/4:ℝ) (1/4),ψ w.1 w.2≤G w) → ψ z.1 z.2=G z →
      ∀ V P : ℝ,HasDerivAt (fun a => ψ a z.2) V z.1 → HasDerivAt (ψ z.1) P z.2 → 0≤V+P^2/2) →
    ∀ᶠ n in atTop,(∫ x in -(c*d^5)..c*d^5,(U (sub n) 0 x)^2)≤d^5 := by
  obtain ⟨C,M,c1,m1,data⟩ := local_real_collar_contact_inputs
  obtain ⟨c,cp,c32,rule⟩ := local_terminal_from_quadratic_contact 1 zero_le_one
  refine ⟨C,M,c,c1,m1,cp,c32,?_⟩
  intro d dp d1 φ realφ p epoch x₀ ρ B A big a1 anti grow ratio T W u old balls jets r L U H μ Z
  have bp (n : ℕ) : 0<B n := (Real.exp_pos 1).trans_le (big n)
  obtain ⟨lp,pos,ncap,ecap,mass,bending,inc⟩ := data φ realφ p epoch x₀ ρ B A (-1) 0 (by norm_num) (by norm_num) big a1 anti
    (by simpa only [mul_neg_one,mul_zero] using old)
    (by simpa only [mul_neg_one,mul_zero] using balls)
    (by simpa only [mul_neg_one,mul_zero,iteratedDeriv_succ,iteratedDeriv_zero] using jets)
  obtain ⟨_,hs,sq,sn,_,et⟩ := local_parent_failure_coefficients B ρ bp grow ratio
  have nv : Tendsto (fun n => ((L n)^3)⁻¹) atTop (𝓝 0) := by
    have point (n : ℕ) : ((L n)^3)⁻¹=((B n)^(-(5/4):ℝ))^2 := sq n
    simpa only [point,zero_pow (by decide : (2:ℕ)≠0)] using sn.pow 2
  let l := 2*(c*d^5)
  have lpos : 0<l := by dsimp [l]; positivity
  have d5 : d^5≤1 := pow_le_one₀ dp.le d1.le
  have l1 : l≤1 := by dsimp [l]; nlinarith only [c32,mul_le_mul_of_nonneg_left d5 cp.le]
  have subfee := local_terminal_fixed_subscale_fees B ρ bp grow ratio l lpos l1
  obtain ⟨F,w,sub,sm,hc,conv,conclude⟩ := rule d dp d1 φ realφ p epoch x₀ r L lp pos ncap ecap nv et subfee mass inc
  refine ⟨F,w,sub,sm,hc,conv,fun n => pos _,fun n => mass _,?_,conclude⟩
  intro n
  exact local_real_collar_energy_budget (φ (sub n)) (realφ _) (p _) (epoch _) (x₀ _) (ρ _) (B _) (-1) 0 M (bp _) (by norm_num) (by norm_num) (pos _) (mass _) (bending _)
end KS.Stability
