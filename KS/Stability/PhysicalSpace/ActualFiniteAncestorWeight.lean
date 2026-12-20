import KS.Stability.FiniteIntervals.ObserverLipschitzTime
import KS.Stability.Estimates.GalileanHeightRectangleBounds

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal BigOperators

namespace KS.Stability

/-- An inherited finite observation is the gap for one actual Galilean
background, on its own actual protected rectangle and foresight age. -/
structure PhysicalFiniteHeightLayer (φ : H1)
    (hφ : star (h1ToL2 φ) = h1ToL2 φ) where
  speed : ℝ
  epoch : ℝ
  a : ℝ
  b : ℝ
  u : ℝ
  v : ℝ
  age : ℝ
  θ : ℝ
  K : NNReal
  L : NNReal
  hab : a ≤ b
  huv : u ≤ v
  hAge : 0 < age
  timeLip : ∀ y ∈ Icc u v,
    LipschitzOnWith K (fun t => physicalKSGalileanHeight φ hφ speed epoch t y) (Icc a b)
  spaceLip : ∀ t ∈ Icc a b, ∀ x ∈ Icc u v, ∀ y ∈ Icc u v,
    |physicalKSGalileanHeight φ hφ speed epoch t x-
      physicalKSGalileanHeight φ hφ speed epoch t y| ≤ (L : ℝ)*|x-y|

noncomputable def PhysicalFiniteHeightLayer.observe {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (p s₀ x t : ℝ) : ℝ :=
  j.θ/2*finiteClippedEnvelopeGap (physicalKSGalileanHeight φ hφ j.speed j.epoch)
    j.hab j.huv j.age (t,x+p*(t-s₀)-j.speed*(t-j.epoch))

/-- Spatial Lipschitz control of the same coordinate-clipped envelope
and height, without extending the PDE or its true propagation. -/
theorem finiteClippedEnvelopeGap_space_lipschitz (H : ℝ → ℝ → ℝ)
    {a b u v h L : ℝ} (hab : a ≤ b) (huv : u ≤ v) (hh : 0 < h) (hL : 0 ≤ L)
    (hX : ∀ t ∈ Icc a b, ∀ x ∈ Icc u v, ∀ y ∈ Icc u v,
      |H t x-H t y| ≤ L*|x-y|) (t x y : ℝ) :
    |finiteClippedEnvelopeGap H hab huv h (t,x)-finiteClippedEnvelopeGap H hab huv h (t,y)| ≤
      (2*L)*|x-y| := by
  let G := fun x => H (projIcc a b hab t) (projIcc u v huv x)
  have HG := clipped_height_lipschitz huv hL (hX _ (projIcc a b hab t).property)
  have HA := twoFootEnvelope_space_lipschitz hh HG x y
  change |(G x-twoFootEnvelope G h x)-(G y-twoFootEnvelope G h y)| ≤ _
  rw [show (G x-twoFootEnvelope G h x)-(G y-twoFootEnvelope G h y) =
    (G x-G y)-(twoFootEnvelope G h x-twoFootEnvelope G h y) by ring]
  exact (abs_sub _ _).trans ((add_le_add (HG x y) HA).trans_eq (by ring))

/-- The same inherited physical weight has a time modulus in any
descendant straight frame. The speed difference enters exactly once. -/
theorem PhysicalFiniteHeightLayer.observe_lipschitz {φ : H1} {hφ}
    (j : PhysicalFiniteHeightLayer φ hφ) (p s₀ x : ℝ) :
    ∃ K : NNReal, LipschitzWith K (j.observe p s₀ x) := by
  let H := physicalKSGalileanHeight φ hφ j.speed j.epoch
  let G := finiteClippedEnvelopeGap H j.hab j.huv j.age
  let y := fun t => x+p*(t-s₀)-j.speed*(t-j.epoch)
  let K : NNReal := ⟨|j.θ/2| * ((j.K : ℝ)+(j.K : ℝ)+2*(j.L : ℝ)*|p-j.speed|),by positivity⟩
  refine ⟨K,LipschitzWith.of_dist_le_mul ?_⟩
  intro t r
  have hX := finiteClippedEnvelopeGap_space_lipschitz H j.hab j.huv j.hAge j.L.coe_nonneg
    j.spaceLip t (y t) (y r)
  have hT := (finiteClippedEnvelopeGap_time_lipschitz (x := y r) H j.hab j.huv
    j.hAge j.timeLip j.spaceLip).dist_le_mul t r
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_add] at hT
  change |G (t,y r)-G (r,y r)| ≤ _ at hT
  change |G (t,y t)-G (t,y r)| ≤ _ at hX
  have hY : |y t-y r|=|p-j.speed| * |t-r| := by
    rw [show y t-y r=(p-j.speed)*(t-r) by dsimp [y]; ring,abs_mul]
  rw [hY] at hX
  rw [Real.dist_eq,Real.dist_eq]
  change |j.θ/2*G (t,y t)-j.θ/2*G (r,y r)| ≤
    (|j.θ/2| * ((j.K : ℝ)+(j.K : ℝ)+2*(j.L : ℝ)*|p-j.speed|))*|t-r|
  rw [←mul_sub,abs_mul]
  have hA := calc
    |G (t,y t)-G (r,y r)| =
        |(G (t,y t)-G (t,y r))+(G (t,y r)-G (r,y r))| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add hX hT
  exact (mul_le_mul_of_nonneg_left hA (abs_nonneg _)).trans_eq (by ring)

theorem physicalFiniteAncestorWeight_time_lipschitz {n : ℕ} {φ : H1} {hφ}
    (layer : Fin n → PhysicalFiniteHeightLayer φ hφ) (p s₀ x : ℝ) :
    ∃ K : NNReal, LipschitzWith K (fun t => ∑ j, (layer j).observe p s₀ x t) := by
  have h (j : Fin n) := (layer j).observe_lipschitz p s₀ x
  choose K hK using h
  refine ⟨∑ j,K j,LipschitzWith.of_dist_le_mul ?_⟩
  intro t r
  rw [Real.dist_eq,Real.dist_eq,← Finset.sum_sub_distrib,NNReal.coe_sum,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
    simpa only [Real.dist_eq] using (hK j).dist_le_mul t r)


end KS.Stability
