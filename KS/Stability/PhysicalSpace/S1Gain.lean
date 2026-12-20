import KS.Stability.Estimates.LinearTotalClock
import KS.Stability.Estimates.UniformWindowCaps
open Set MeasureTheory
open scoped NNReal BigOperators
namespace KS.Stability

/-- Integrated balance on a genuine window, with the energy measured by a
single functional in absolute physical time. It can therefore be joined
at a window boundary without an energy-equivalence charge. -/
structure PhysicalS1Window (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (k Q w v gB gb : ℝ) (G : ℝ → L2 → ℝ) where
  o : ℝ
  W : ℝ
  width_pos : 0 < W
  width_bound : 2*(53+Q)*k^3*T.val ≤ W
  scale : 1 ≤ k*W
  base : ℝ → ℝ
  localRate : ℤ → ℝ → ℝ
  base_int : IntegrableOn base (Ioc 0 T.val)
  local_int : ∀ i, IntegrableOn (localRate i) (Ioc 0 T.val)
  base_pos : 0 ≤ᵐ[volume] base
  local_pos : ∀ i, 0 ≤ᵐ[volume] localRate i
  base_budget : (∫ u in Ioc 0 T.val,base u) ≤ gB
  local_budget : ∀ i, (∫ u in Ioc 0 T.val,localRate i u) ≤ gb
  energy_cts : ∀ f : realL2Space, ContinuousOn
    (fun u => G (s.val+u) (windowU φ hφ s T hs f (projIcc 0 T.val T.property u))) (Icc 0 T.val)
  balance : ∀ (f : realL2Space) (z : TimeInterval T),
    let U := windowU φ hφ s T hs f
    let θ := projIcc 0 T.val T.property
    let S := fun i : ℤ => Ico (o+(i:ℝ)*W) (o+((i:ℝ)+1)*W)
    let L := fun u => ∑' i, localRate i u*‖blockProjection (S i) measurableSet_Ico (U (θ u))‖^2
    let E := fun u => G (s.val+u) (U (θ u))
    IntegrableOn L (Ioc 0 z.val) ∧ E z.val-E 0 ≤ (∫ u in Ioc 0 z.val,base u*E u)+(∫ u in Ioc 0 z.val,L u)

theorem physical_S1_gain (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (k Q w v gB gb : ℝ) (G : ℝ → L2 → ℝ)
    (K : PhysicalS1Window φ hφ s T hs k Q w v gB gb G)
    (hk : 1 ≤ k) (hQ₀ : 0 ≤ Q) (hw : 0 < w) (hv : 0 ≤ v) (hgB : 0 ≤ gB) (hgb : 0 ≤ gb)
    (hM : ∀ r ∈ Icc s.val (s.val+T.val), ∀ x, |physicalKSHeightSlope φ hφ r x| ≤ k^3)
    (hQ : ∀ r ∈ Icc s.val (s.val+T.val), ∀ x, |deriv (physicalKSHeightSlope φ hφ r) x| ≤ Q*k^4)
    (hg : ∀ u ∈ Icc s.val (s.val+T.val), ∀ f : L2, w*‖f‖^2 ≤ G u f ∧ G u f ≤ v*‖f‖^2)
    (f : realL2Space) :
    let q := Real.exp (-1/2)
    let D := 2*Real.exp (1/2)*((1-q)⁻¹+(1-q)⁻¹*q)
    let g := gB+gb
    let N := Real.sqrt (((v+D*g)/w)*Real.exp ((1+3/w)*g))
    let p := Real.exp (-1/4)
    let c := (max N (Real.sqrt 2)/p)*((1-p)⁻¹+(1-p)⁻¹*p)
    let U := windowU φ hφ s T hs
    G (s.val+T.val) (U f (terminalTime T))-G s.val f.val ≤ (v*gB+gb)*(c*c/w)*G s.val f.val := by
  intro q D g N p c U
  let θ := projIcc 0 T.val T.property
  let E := fun (y : realL2Space) u => G (s.val+u) (U y (θ u))
  have HE (y : realL2Space) (z : TimeInterval T) : E y z.val=G (s.val+z.val) (U y z) := by
    have he : θ z.val=z := projIcc_of_mem _ z.property
    exact congrArg (fun t => G (s.val+z.val) (U y t)) he
  have hi (y : realL2Space) : E y 0=G s.val y.val := by
    have hz := HE y (initialTime T)
    change E y 0=G (s.val+0) (U y (initialTime T)) at hz
    have he : U y (initialTime T)=y.val := (unique_physical_l2_flow φ hφ s T hs).exists.choose_spec.2.1 y
    exact hz.trans (congrArg₂ G (add_zero _) he)
  have H := physical_window_from_S1 φ hφ s T hs k Q hk hQ₀ hM hQ K.o K.W K.width_pos K.width_bound K.scale
    K.base K.localRate w v gB gb hw hv hgB hgb K.base_int K.local_int K.base_pos K.local_pos
    K.base_budget K.local_budget E f K.energy_cts (by
      intro y z; rw [HE]; exact hg _ ⟨le_add_of_nonneg_right z.property.1,add_le_add le_rfl z.property.2⟩ _) K.balance (terminalTime T)
  rw [HE,hi] at H
  exact H

end KS.Stability