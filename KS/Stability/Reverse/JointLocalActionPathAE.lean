import KS.Stability.DeepWings.ActualForesightPathAE
open Set Filter MeasureTheory
open scoped NNReal Topology
namespace KS.Stability

/-- Finite-height action and receiver velocity are simultaneously
differentiable a.e. on the actual protected time interval. -/
theorem reverse_joint_local_action_path_ae (H : ℝ→ℝ→ℝ)
    {a b u v h Q B : ℝ} (uv : u≤v) (hp : 0<h) (Qp : 0≤Q) (Bp : 0≤B)
    (space : ∀ x∈Icc u v,|x|≤B) (z : ℝ→ℝ) (K J : ℝ≥0)
    (zh : LipschitzOnWith J z (Icc a b)) (zr : ∀ t∈Icc a b,|z t|≤Q)
    (HC : ∀ t∈Icc a b,ContinuousOn (H t) (Icc u v))
    (height : ∀ x∈Icc u v,LipschitzOnWith K (fun t => H t x) (Icc a b)) :
    let F := fun t => finiteProtectedHLValue (H t) u v h (z t)
    ∀ᵐ τ ∂(volume.restrict (Ioc a b)),
      HasDerivAt z (deriv z τ) τ ∧ HasDerivAt F (deriv F τ) τ := by
  intro F
  let A := fun t x => shallowForesightAction (H t) h (z t) x
  let C : ℝ≥0 := ⟨(K:ℝ)+(Q+B)*(J:ℝ)/h,by positivity⟩
  have bd (t : ℝ) (ht : t∈Icc a b) : BddBelow ((A t) '' Icc u v) :=
    (isCompact_Icc.image_of_continuousOn ((HC t ht).add (((continuousOn_const.sub continuousOn_id).pow 2).div_const _))).bddBelow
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
  have fl : LipschitzOnWith C F (Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro t ht s hs
    rw [Real.dist_eq,Real.dist_eq,abs_le]
    have inverse := side s t hs ht
    rw [abs_sub_comm s t] at inverse
    exact ⟨by linarith only [inverse],by linarith only [side t s ht hs]⟩

  have zO := zh.mono (show Ioo a b⊆Icc a b from Ioo_subset_Icc_self)
  have fO := fl.mono (show Ioo a b⊆Icc a b from Ioo_subset_Icc_self)
  rw [←restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_of_ae zO.ae_differentiableWithinAt_of_mem_real,
    ae_restrict_of_ae fO.ae_differentiableWithinAt_of_mem_real,
    ae_restrict_mem measurableSet_Ioo] with τ dz df hτ
  have n := Ioo_mem_nhds hτ.1 hτ.2
  exact ⟨((dz hτ).differentiableAt n).hasDerivAt,((df hτ).differentiableAt n).hasDerivAt⟩

end KS.Stability
