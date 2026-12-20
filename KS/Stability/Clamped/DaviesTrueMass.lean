import KS.Stability.Clamped.DaviesRegularizedLine
import KS.Stability.Clamped.DaviesEndpointLimit
import KS.Stability.Estimates.VanishCommutator
import KS.Stability.PhysicalSpace.LinearizedHeightActualStrongJetLimit

open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ENNReal Topology
namespace KS.Stability

/-- All smoothing and spatial-cutoff errors have been removed. The same
weighted mass of the true physical trajectory occurs at both endpoints
and at every intermediate physical time. -/
theorem davies_true_mass (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    (s T : ℝ≥0) (hs : 0 < s) (p : H1) (P : C(TimeInterval T,H1))
    (hP : IsPhysicalLinearizedHeight φ hφ s T p P)
    (u v : TimeInterval T) (hu : 0 < (u : ℝ)) (huv : (u : ℝ) ≤ v)
    (m z Q : ℝ) (hm : 1 ≤ |m|)
    (hM : ∀ t ∈ Icc ((s : ℝ)+u) ((s : ℝ)+v), ∀ x, |physicalKSHeightSlope φ hφ t x| ≤ |m|^3)
    (hQ : ∀ t ∈ Icc ((s : ℝ)+u) ((s : ℝ)+v), ∀ x, |deriv (physicalKSHeightSlope φ hφ t) x| ≤ Q * |m|^4) :
    let w := daviesWeight m z
    let E := fun t : TimeInterval T => ∫ x, w x*((h1ToL2 (P t) x).re)^2
    E v - E u ≤ (53+Q)*m^4*(∫ t in ((s : ℝ)+u)..((s : ℝ)+v), E (projIcc 0 (T : ℝ) T.property (t-s))) := by
  intro w E
  let a := (s : ℝ)+(u : ℝ); let c := (s : ℝ)+(v : ℝ)
  let μ := (volume.restrict (Ioc a c)).prod (volume : Measure ℝ)
  let ti := fun t => projIcc 0 (T : ℝ) T.property (t-s)
  let τ := fun t => (s : ℝ)+(ti t : ℝ)
  let ε := fun n : ℕ => ((n : ℝ)+1)⁻¹
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  let ρ := fun n => physicalLinearizedHeightMollifier (ε n) (hε n)
  have hc (n : ℕ) := physicalLinearizedHeightMollifier_spec (ε n) (hε n)
  let V := fun n => linearizedHeightRegularizedValue φ hφ s T p P (centeredLinearizedHeightKernel (ρ n))
  let J := fun n (q : ℝ × ℝ) => V n (τ q.1) q.2
  obtain ⟨L,G,hG,hmatch,hbase,_,_,hJ,hGL,hlim⟩ := hP.mollified_jets_strong_L2 φ hφ s T p P u v hu huv
  have hJ' (n : ℕ) : MemLp (J n) 2 μ := hJ n 0
  have hwc := (davies_weight_caps m z).1.continuous
  have hb (x : ℝ) : |w x| ≤ 1 := (abs_of_pos ((davies_weight_caps m z).2 x).1).trans_le
    ((davies_weight_caps m z).2 x).2.1
  have hw : MemLp w ∞ volume := memLp_top_of_bound hwc.aestronglyMeasurable 1 (.of_forall hb)
  let W := fun q : ℝ × ℝ => w q.2
  have hW : MemLp W ∞ μ := memLp_top_of_bound (hwc.comp continuous_snd).aestronglyMeasurable 1
    (.of_forall fun q => hb q.2)
  have hL : Tendsto (fun n => (hJ' n).toLp (J n)) atTop (𝓝 ((hGL 0).toLp (G 0))) := hlim 0
  have pair (f : ℝ × ℝ → ℝ) (hf : MemLp f 2 μ) :
      (∫ q, W q*(hf.toLp f q)*(hf.toLp f q) ∂μ) = ∫ q, W q*(f q)^2 ∂μ := by
    apply integral_congr_ae; filter_upwards [hf.coeFn_toLp] with q h; rw [h]; ring
  have H := strong_jet_pairing μ W hW _ _ _ _ hL hL
  rw [pair _ _] at H
  have hbulk := H.congr (fun n => pair _ (hJ' n))
  let rate := ((53+Q)/2)*m^4
  let ERR := fun n (t x : ℝ) => centeredLinearizedHeightDriftError (ρ n) (physicalKSHeightSlope φ hφ t)
    (fun y => (h1D1 (P (ti t)) y).re) x
  have Hn (n : ℕ) : ∃ C : ℝ × ℝ → ℝ, (∀ t ∈ Icc a c, ∀ x, C (t,x)=ERR n t x) ∧
      (∫ x, w x*((V n c x)^2/2-(V n a x)^2/2)) ≤
        rate*(∫ q, W q*(J n q)^2 ∂μ)+(∫ q, W q*(J n q*C q) ∂μ) := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hc n
    obtain ⟨C,_,he,_,hB⟩ := davies_regularized_line φ hφ s T hs p P hP (ρ n) (ε n)
      h₁ h₂ h₃ h₄ h₅ u v hu huv m z Q hm hM hQ
    exact ⟨C,he,hB⟩
  choose C hC hE using Hn
  obtain ⟨B,_,hcap⟩ := all_rectangle_commutators φ hφ s T p P hP u v hu huv
  have herr (n : ℕ) := by
    obtain ⟨h₁,_,h₃,h₄,h₅⟩ := hc n
    exact hcap (ρ n) (ε n) h₁ h₃ h₄ h₅ (C n) (hC n)
  have he₀ : Tendsto ε atTop (𝓝 0) := by simpa [ε,one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hvan := vanish_commutator μ W hW J C (G 0) hJ' (fun n => (herr n).1) (hGL 0) hL ε he₀ B (fun n => (herr n).2)
  let En := fun n (t : TimeInterval T) => ∫ x, w x*(V n ((s : ℝ)+t) x)^2
  have hen (t : TimeInterval T) : Tendsto (fun n => En n t) atTop (𝓝 (E t)) :=
    davies_endpoint_limit φ hφ s T p P hP t w hw
  have integ (n : ℕ) (t : TimeInterval T) : Integrable (fun x => w x*(V n ((s : ℝ)+t) x)^2) volume := by
    obtain ⟨_,_,hi⟩ := hP.regularized_jet_sq_integral φ hφ s T p P (ρ n) (hc n).1 (hc n).2.1 0
    exact ((hi t).1.bdd_mul hwc.aestronglyMeasurable (.of_forall hb))
  have hspl (n : ℕ) : (∫ x, w x*((V n c x)^2/2-(V n a x)^2/2)) = (En n v-En n u)/2 := by
    have hpt (x : ℝ) : w x*((V n c x)^2/2-(V n a x)^2/2) =
        (w x*(V n c x)^2)/2-(w x*(V n a x)^2)/2 := by ring
    simp_rw [hpt]
    rw [integral_sub (f := fun x => (w x*(V n c x)^2)/2) (g := fun x => (w x*(V n a x)^2)/2)
      ((integ n v).div_const 2) ((integ n u).div_const 2),integral_div,integral_div]
    dsimp only [En,a,c]; ring
  have hfin (n : ℕ) : (En n v-En n u)/2 ≤ rate*(∫ q, W q*(J n q)^2 ∂μ)+(∫ q, W q*J n q*C n q ∂μ) := by
    rw [← hspl]; simpa only [mul_assoc] using hE n
  have hh := le_of_tendsto_of_tendsto (((hen v).sub (hen u)).div_const 2)
    ((hbulk.const_mul rate).add hvan) (.of_forall hfin)
  have hgi : Integrable (fun q => W q*(G 0 q)^2) μ :=
    (hG 0).2.bdd_mul (hwc.comp continuous_snd).aestronglyMeasurable (.of_forall fun q => hb q.2)
  have hac : a ≤ c := add_le_add_right huv _
  have hid : (∫ q, W q*(G 0 q)^2 ∂μ) = ∫ t in a..c, E (ti t) := by
    rw [integral_prod _ hgi,intervalIntegral.integral_of_le hac]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    let d := timeNNReal u
    let ud := projIcc (d : ℝ) (T : ℝ) u.property.2 (t-s)
    have hdu : t-s ∈ Icc (d : ℝ) (T : ℝ) := by
      change (s : ℝ)+u < t ∧ t ≤ (s : ℝ)+v at ht
      change (u : ℝ) ≤ t-s ∧ _; constructor <;> linarith only [ht.1,ht.2,v.property.2]
    have hi₀ : t-s ∈ Icc 0 (T : ℝ) := ⟨u.property.1.trans hdu.1,hdu.2⟩
    have H₁ : includeTimeIntervalFrom d T ud = ti t := by
      apply Subtype.ext
      exact (congrArg Subtype.val (Set.projIcc_of_mem u.property.2 hdu)).trans
        (congrArg Subtype.val (Set.projIcc_of_mem T.property hi₀)).symm
    apply integral_congr_ae
    filter_upwards [hmatch 0 t] with x hx
    change G 0 (t,x) = ((L 0 ud) x).re at hx
    rw [hbase,H₁] at hx
    change w x*(G 0 (t,x))^2 = _
    rw [hx]
  rw [hid,add_zero] at hh
  dsimp only [rate] at hh
  linarith only [hh]

end KS.Stability