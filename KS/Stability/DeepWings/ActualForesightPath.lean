import KS.Stability.DeepWings.ActualForesightSpeed
import Mathlib.Analysis.BoundedVariation
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal Topology
namespace KS.Stability

/-- Along a physical Lipschitz observer the value of the actual finite
birth action is Lipschitz. The modulus may use the finite spatial
window; its magnitude is needed only for a.e. differentiability. -/
theorem actual_deep_wing_foresight_along_path_lipschitz (φ : H1)
    (realφ : star (h1ToL2 φ)=h1ToL2 φ) {a b u v h Q B : ℝ} (uv : u≤v)
    (hp : 0<h) (Qp : 0≤Q) (Bp : 0≤B)
    (pos : 0<a) (space : ∀ x∈Icc u v,|x|≤B)
    (z : ℝ → ℝ) (K J : ℝ≥0)
    (zh : LipschitzOnWith J z (Icc a b))
    (zr : ∀ t∈Icc a b,|z t|≤Q)
    (height : ∀ x∈Icc u v,LipschitzOnWith K (fun t => physicalKSHeight φ realφ t x) (Icc a b)) :
    ∃ C : ℝ≥0,LipschitzOnWith C
      (fun t => finiteProtectedHLValue (physicalKSHeight φ realφ t) u v h (z t)) (Icc a b) := by
  let H := physicalKSHeight φ realφ
  let A := fun t x => shallowForesightAction (H t) h (z t) x
  let F := fun t => finiteProtectedHLValue (H t) u v h (z t)
  let C : ℝ≥0 := ⟨(K:ℝ)+(Q+B)*(J:ℝ)/h,by positivity⟩
  have HC (t : ℝ) (ht : t∈Icc a b) : Continuous (H t) :=
    continuous_iff_continuousAt.mpr (fun x =>
      (physicalKSHeight_derivative_laws φ realφ (pos.trans_le ht.1) x).1.continuousAt)
  have bd (t : ℝ) (ht : t∈Icc a b) : BddBelow ((A t) '' Icc u v) :=
    (isCompact_Icc.image ((HC t ht).add (((continuous_const.sub continuous_id).pow 2).div_const _))).bddBelow
  have act (t s : ℝ) (ht : t∈Icc a b) (hs : s∈Icc a b) (x : ℝ) (hx : x∈Icc u v) :
      |A t x-A s x|≤(C:ℝ)*|t-s| := by
    have htPrice := (height x hx).dist_le_mul t ht s hs
    have Z := zh.dist_le_mul t ht s hs
    simp only [Real.dist_eq] at htPrice Z
    have X : |(z t-x)+(z s-x)|≤2*(Q+B) := by
      exact (abs_add_le ..).trans ((add_le_add
        ((abs_sub _ _).trans (add_le_add (zr t ht) (space x hx)))
        ((abs_sub _ _).trans (add_le_add (zr s hs) (space x hx)))).trans_eq (by ring))
    have bdq : |((z t-x)^2-(z s-x)^2)/(2*h)|≤(Q+B)*(J:ℝ)/h*|t-s| := by
      rw [show (z t-x)^2-(z s-x)^2=(z t-z s)*((z t-x)+(z s-x)) by ring,
        abs_div,abs_mul,abs_of_pos (by positivity : 0<2*h)]
      have price := mul_le_mul Z X (abs_nonneg _) (mul_nonneg J.coe_nonneg (abs_nonneg _))
      exact (div_le_div_of_nonneg_right price (by positivity : 0≤2*h)).trans_eq (by
        field_simp [hp.ne'])
    have Eq : A t x-A s x=H t x-H s x+((z t-x)^2-(z s-x)^2)/(2*h) := by
      dsimp only [A,shallowForesightAction]
      ring
    rw [Eq]
    exact (abs_add_le ..).trans ((add_le_add htPrice bdq).trans_eq (by
      change (K:ℝ)*|t-s|+(Q+B)*(J:ℝ)/h*|t-s|=((K:ℝ)+(Q+B)*(J:ℝ)/h)*|t-s|
      ring))
  have side (t s : ℝ) (ht : t∈Icc a b) (hs : s∈Icc a b) :
      F t≤F s+(C:ℝ)*|t-s| := by
    have D : F t-(C:ℝ)*|t-s|≤F s := by
      apply le_csInf ((nonempty_Icc.mpr uv).image _)
      rintro _ ⟨x,hx,rfl⟩
      have U : F t≤ A t x := csInf_le (bd t ht) ⟨x,hx,rfl⟩
      have L := (le_abs_self _).trans (act t s ht hs x hx)
      linarith only [U,L]
    linarith only [D]
  refine ⟨C,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro t ht s hs
  rw [Real.dist_eq,Real.dist_eq,abs_le]
  have inverse := side s t hs ht
  rw [abs_sub_comm s t] at inverse
  exact ⟨by linarith only [inverse],by linarith only [side t s ht hs]⟩

end KS.Stability
