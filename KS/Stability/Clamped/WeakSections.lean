import KS.Stability.Clamped.TestEvolution
import KS.Stability.Clamped.WeakLimit
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology
namespace KS.Stability
abbrev TestFamily := Finset clampedSubspace
noncomputable def testFilter : Ultrafilter TestFamily := Ultrafilter.of atTop

def SectionSolves {T : ℝ≥0} (P : PhysicalSection T)
    (d : C(TimeInterval T,ℝ)) (hd : ∀ t,0 < d t) (U : C(TimeInterval T × ℝ,ℝ)) (v e : ℝ) : Prop :=
  ∀ t : TimeInterval T,∀ i,HasDerivAt (fun r => P.X r i)
    (∑ j,(clampedEntry d hd U v e (P.b j) (P.b i) (P.rep j).1 (P.rep i).1) t*P.X t.val j) t.val

noncomputable def sectionDiss {T : ℝ≥0} (P : PhysicalSection T)
    (d : C(TimeInterval T,ℝ)) (r : ℝ) : ℝ :=
  let t := projIcc 0 T.val T.property r
  (d t)⁻¹^4*∫ y in (0:ℝ)..1,(∑ i,P.X t.val i*iteratedDeriv 2 (P.b i) y)^2

set_option maxHeartbeats 850000 in
theorem clamped_weak_time_sections {T : ℝ≥0} (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s : ℝ) (hs : 0 < s) (l d : C(TimeInterval T,ℝ)) (hd : ∀ t,0 < d t)
    (v e M : ℝ) (hM : ∀ t : TimeInterval T,∀ y ∈ Icc (0:ℝ) 1,
      deriv (physicalKSHeightSlope φ hφ (s+t.val)) (l t+d t*y) ≤ M) (f : CellL2) :
    ∃ (P : TestFamily → PhysicalSection T) (W : TimeInterval T → CellL2),
      (∀ S,SectionSolves (P S) d hd (pulledPhysicalSlope φ hφ s hs l d) v e) ∧
      (∀ S,∀ x : clampedSubspace,x ∈ S → ∃ c : Fin (P S).n → ℝ,(x : CellL2)=∑ i,c i • (P S).z i) ∧
      (∀ S,∀ t : TimeInterval T, Real.exp (-(1+M)*t.val)*‖(P S).path t.val‖^2 +
        (∫ r in (0:ℝ)..t.val,Real.exp (-(1+M)*r)*sectionDiss (P S) d r) ≤ ‖f‖^2) ∧
      (∀ t,‖W t‖ ≤ Real.sqrt (Real.exp ((1+M)*t.val)*‖f‖^2)) ∧
      (∀ t x,Tendsto (fun S => inner ℝ ((P S).path t.val) x) testFilter (𝓝 (inner ℝ (W t) x))) ∧
      ∀ x : clampedSubspace,inner ℝ (W ⟨0,le_rfl,T.property⟩) x.val = inner ℝ f x.val := by
  classical
  let V := fun S : TestFamily => S.image (fun x => x.val)
  have hV (S) : ∀ x ∈ V S,x ∈ clampedSubspace := by
    intro x hx; obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hx; exact w.property
  choose P hspan hinit hODE henergy using fun S =>
    physical_finite_test_evolution φ hφ s hs l d hd v e M hM f (V S) (hV S)
  have bound (t : TimeInterval T) (S : TestFamily) :
      ‖(P S).path t.val‖ ≤ Real.sqrt (Real.exp ((1+M)*t.val)*‖f‖^2) := by
    have H := henergy S t
    have hp : 0 ≤ ∫ r in (0:ℝ)..t.val,Real.exp (-(1+M)*r)*sectionDiss (P S) d r :=
      intervalIntegral.integral_nonneg t.property.1 (fun r _ => mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _))))
    change Real.exp (-(1+M)*t.val)*‖(P S).path t.val‖^2+_ ≤ ‖f‖^2 at H
    have H' : Real.exp (-(1+M)*t.val)*‖(P S).path t.val‖^2 ≤ ‖f‖^2 := by
      exact (le_add_of_nonneg_right hp).trans H
    apply Real.le_sqrt_of_sq_le
    have HH := mul_le_mul_of_nonneg_left H' (Real.exp_pos ((1+M)*t.val)).le
    simpa only [← mul_assoc,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,one_mul] using HH
  choose W hW hw using fun (t : TimeInterval T) => hilbert_weak_limit testFilter
    (fun S => (P S).path t.val) _ (Real.sqrt_nonneg _) (bound t)
  refine ⟨P,W,hODE,fun S x hx => hspan S x.val (Finset.mem_image_of_mem _ hx),henergy,hW,hw,?_⟩
  intro x
  let t₀ : TimeInterval T := ⟨0,le_rfl,T.property⟩
  have he : ∀ᶠ S : TestFamily in (testFilter : Filter TestFamily),
      inner ℝ ((P S).path t₀.val) x.val = inner ℝ f x.val := by
    apply (Ultrafilter.of_le (atTop : Filter TestFamily))
    filter_upwards [eventually_ge_atTop ({x} : TestFamily)] with S hS
    exact hinit S x.val (Finset.mem_image_of_mem _ (hS (Finset.mem_singleton_self x)))
  exact tendsto_nhds_unique (hw t₀ x.val) (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm))

end KS.Stability