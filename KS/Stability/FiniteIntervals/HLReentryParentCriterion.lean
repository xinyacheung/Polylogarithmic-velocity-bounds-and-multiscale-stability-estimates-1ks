import KS.Stability.FiniteIntervals.HLReentryPhysicalIteration
import KS.Stability.FiniteIntervals.HLReentryTubeJets
open Set MeasureTheory SchwartzMap Finset
namespace KS.Stability
/-- Uniform local terminal contraction with the two old true jets consumed
by the compactness estimates. This is the pending entropy implication,
expressed as a proposition on actual positive-time KS fields. -/
def KSLocalParentContraction (C d l F η : ℝ) : Prop :=
  ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p s X ρ B A : ℝ),
    0<ρ → F≤B → 1≤A → ρ^2*B^(3/4:ℝ)≤η →
    let T := B^(3/2:ℝ)
    let W := C*B*(1+Real.log (2+A+B))
    let U := physicalKSNormalizedVelocity φ hφ p s X ρ
    (∀ τ∈Icc (-T) 0,0<s+ρ^4*τ) →
    (∀ τ∈Icc (-T) 0,∀ y∈Icc (-W) W,(∫ x in y-B..y+B,(U τ x)^2)≤1) →
    (∀ τ∈Icc (-T) 0,∀ y∈Icc (-W) W,|U τ y|≤A ∧ |iteratedDeriv 2 (U τ) y|≤A) →
    (∫ x in -(l*B)..l*B,(U 0 x)^2)≤d^5
/-- Every finite iterate has a true physical small mass, using a single
old physical cap for all jets. The only analytic parent rule is the stated
terminal contraction. -/
theorem finite_HL_reentry_from_parent_criterion :
    ∃ J : ℝ,1≤J ∧ ∀ {C d l F η : ℝ}, 1≤C → 0<d → 0<l →
    KSLocalParentContraction C d l F η →
    ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p q epoch a b u v x₀ r k B D S : ℝ),
      0<r → r^2≤1 → 0<a-4*r^4 → 0<k → 0<B → 0≤D → 0≤S →
      let M := (r^3)⁻¹
      let X := x₀-q*(b-epoch)
      let kN := fun i : ℕ => d^i*k
      let BN := fun i : ℕ => (d*l)^i*B
      let rN := fun i : ℕ => r/(kN i)
      let A := fun i : ℕ => J*(1+(kN i)⁻¹^5)
      let T := fun i : ℕ => (BN i)^(3/2:ℝ)
      let W := fun i : ℕ => C*BN i*(1+Real.log (2+A i+BN i))
      let V := physicalKSGalileanVelocity φ hφ (p+q) epoch
      let mass := fun (i : ℕ) (s z : ℝ) => (rN i)^5*(∫ x in z-rN i*BN i..z+rN i*BN i,(V s x)^2)≤1
      |q|≤M → (∀ t∈Icc (a-4*r^4) b,∀ z∈Icc (u-8*r) (v+8*r),
        |physicalKSGalileanVelocity φ hφ p epoch t z|≤M) →
      a≤b-D → u≤x₀-(S+M*D) → x₀+(S+M*D)≤v →
      (∀ s∈Icc (b-D) b,∀ z,|z-X|≤S → mass 0 s z) →
      ∀ n : ℕ,(∀ i<n,F≤BN i ∧ (rN i)^2*(BN i)^(3/4:ℝ)≤η) →
      ∀ s∈Icc (b-D+∑ i∈range n,(rN i)^4*T i) b,∀ z,|z-X|≤S-(∑ i∈range n,rN i*W i) → mass n s z := by
  obtain ⟨J,J1,protect⟩ := finite_HL_reentry_tube_jets
  refine ⟨J,J1,?_⟩
  intro C d l F η C1 dp lp parent φ hφ p q epoch a b u v x₀ r k B D S rp r1 past kp bp nonT nonS M X kN BN rN A T W V mass hq cap tbuf left right first n scale s hs z hz
  have ki (i : ℕ) : 0<kN i := mul_pos (pow_pos dp _) kp
  have bi (i : ℕ) : 0<BN i := mul_pos (pow_pos (mul_pos dp lp) _) bp
  have ri (i : ℕ) : 0<rN i := div_pos rp (ki _)
  have ap (i : ℕ) : 1≤A i := one_le_mul_of_one_le_of_one_le J1 (by have := pow_nonneg (inv_nonneg.mpr (ki i).le) 5; linarith)
  have tp (i : ℕ) : 0≤T i := Real.rpow_nonneg (bi _).le _
  have wp (i : ℕ) : 0≤W i := by
    have := Real.log_nonneg (by linarith only [ap i,bi i] : 1≤2+A i+BN i)
    dsimp only [W]; positivity
  have nr (i : ℕ) : rN (i+1)=rN i/d := by dsimp only [rN,kN]; rw [pow_succ]; ring
  have nb (i : ℕ) : BN (i+1)=d*l*BN i := by dsimp only [BN]; rw [pow_succ]; ring
  let time := fun i : ℕ => ∑ j∈range i,(rN j)^4*T j
  let side := fun i : ℕ => ∑ j∈range i,rN j*W j
  let valid := fun (i : ℕ) (t x : ℝ) => t∈Icc (b-D+time i) b ∧ |x-X|≤S-side i
  have pull (i : ℕ) (t x : ℝ) (pt : valid (i+1) t x) (τ : ℝ) (hτ : τ∈Icc (-(T i)) 0)
      (y : ℝ) (hy : y∈Icc (-(W i)) (W i)) :
      t+(rN i)^4*τ∈Icc (b-D) b ∧ |x+rN i*y-X|≤S := by
    have t₀ : 0≤time i := sum_nonneg (fun j _ => mul_nonneg (pow_nonneg (ri j).le _) (tp j))
    have s₀ : 0≤side i := sum_nonneg (fun j _ => mul_nonneg (ri j).le (wp j))
    have low := pt.1.1; have wing := pt.2
    change b-D+time (i+1)≤t at low
    change |x-X|≤S-side (i+1) at wing
    rw [show time (i+1)=time i+(rN i)^4*T i from sum_range_succ ..] at low
    rw [show side (i+1)=side i+rN i*W i from sum_range_succ ..] at wing
    have price := mul_le_mul_of_nonneg_left hτ.1 (pow_nonneg (ri i).le 4)
    have upper := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (ri i).le 4) hτ.2
    have dist := abs_add_le (x-X) (rN i*y)
    rw [abs_mul,abs_of_pos (ri i)] at dist
    rw [show x+rN i*y-X=(x-X)+rN i*y by ring]
    exact ⟨⟨by linarith only [low,t₀,price],by linarith only [pt.1.2,upper]⟩,by linarith only [dist,wing,s₀,mul_le_mul_of_nonneg_left (abs_le.mpr hy) (ri i).le]⟩
  apply finite_HL_reentry_physical_iteration φ hφ (p+q) epoch b X D S d l rN BN T W A n dp ri tp wp nr nb _ _ _ n le_rfl s z ⟨hs,hz⟩
  · intro t x pt; exact first t (by simpa only [range_zero,sum_empty,add_zero] using pt.1) x (by simpa only [range_zero,sum_empty,sub_zero] using pt.2)
  · intro i _ t x pt τ hτ y hy
    have within := pull i t x pt τ hτ y hy
    exact protect φ hφ p q epoch a b u v x₀ r (kN i) D S t x τ y rp (ki _) r1 past hq cap tbuf left right within.1 within.2
  · intro i hi t x pt
    apply parent φ hφ (p+q) t (x+(p+q)*(t-epoch)) (rN i) (BN i) (A i) (ri i) (scale i hi).1 (ap i) (scale i hi).2
    intro τ hτ
    have within := (pull i t x pt τ hτ 0 (by constructor <;> linarith only [wp i])).1
    exact (past.trans_le (sub_le_self a (by positivity))).trans_le (tbuf.trans within.1)
end KS.Stability
