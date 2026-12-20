import KS.Stability.Estimates.GapWeakMaterial

open Set Filter MeasureTheory

namespace KS.Stability

/-- Certified location of the actual component endpoints used by the measurable
foot fields. The geometry is nonnegative, bounded also at a contact point. -/
theorem actual_foot_costs (φ : H1) (hφ : star (h1ToL2 φ) = h1ToL2 φ)
    {h a c t L : ℝ} (hh : 0 < h) (ha : 0 < a) (hac : a ≤ c) (ht : t ∈ Icc a c)
    (hL : 0 ≤ L) (hlip : ∀ y z, |physicalKSHeight φ hφ t y-physicalKSHeight φ hφ t z| ≤ L*|y-z|)
    (x : ℝ) :
    let l := physicalKSLeftFoot φ hφ h hac (t,x)
    let r := physicalKSRightFoot φ hφ h hac (t,x)
    l ≤ x ∧ x ≤ r ∧ r-l ≤ 4*h*L ∧
    0 ≤ physicalKSFootGeometry φ hφ h hac (t,x) ∧ physicalKSFootGeometry φ hφ h hac (t,x) ≤ 2*L^2 ∧
    ∀ E : ℝ, (∀ y ∈ Icc l r, |physicalKSHeightLinearTerm φ hφ t y| ≤ E) →
      |physicalKSFootError φ hφ h hac (t,x)| ≤ E := by
  let H := physicalKSHeight φ hφ t
  let l := physicalKSLeftFoot φ hφ h hac (t,x)
  let r := physicalKSRightFoot φ hφ h hac (t,x)
  have he : l ≤ x ∧ x ≤ r ∧ r-l ≤ 4*h*L := by
    rcases lt_or_eq_of_le (sub_nonneg.mp (twoFootEnvelope_gap_bound hh hlip x).1) with hs|hs
    · obtain ⟨u,v,hu,hv,hcu,hcv,hall,hatt⟩ := twoFootEnvelope_gap_component_feet hh hlip
        (fun y => (physicalKSHeight_derivative_laws φ hφ (ha.trans_le ht.1) y).1) hs
      obtain ⟨hlu,hrv⟩ := physicalKSFeet_eq_component φ hφ hac ht hu.le hv.le
        (sub_eq_zero.mpr hcu.symm) (sub_eq_zero.mpr hcv.symm)
        (fun _ hy => sub_pos.mpr (hall _ hy)) (Or.inl ⟨hu,hv⟩)
      change l = u at hlu
      change r = v at hrv
      rw [hlu,hrv]
      refine ⟨hu.le,hv.le,?_⟩
      have hp := sub_pos.mpr (hu.trans hv)
      let w := (x-u)/(v-u)
      have hw : w ≤ 1 := (div_le_one hp).mpr (by linarith)
      have hbar : x = (1-w)*u+w*v := by dsimp [w]; field_simp [hp.ne']; ring
      have Hs := twoFootAction_span_bound hh hlip hu.le hv.le (hu.trans hv)
        (div_pos (sub_pos.mpr hu) hp).le hw hbar
      by_contra! hbad
      have hc : 0 ≤ 1/(2*h)-2*L/(v-u) := sub_nonneg.mpr
        ((div_le_div_iff₀ hp (by positivity : 0 < 2*h)).mpr (by linarith))
      linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr hv.le)) hc,Hs,hatt,hs]
    · have hzero : physicalKSHeightGap φ hφ h t x = 0 := sub_eq_zero.mpr hs.symm
      obtain ⟨hl,hr⟩ := physicalKSFeet_eq_component φ hφ hac ht le_rfl le_rfl hzero hzero
        (fun _ h => (lt_irrefl x (h.1.trans h.2)).elim) (Or.inr ⟨rfl,rfl⟩)
      change l = x at hl
      change r = x at hr
      rw [hl,hr]; exact ⟨le_rfl, le_rfl,by rw [sub_self]; positivity⟩
  obtain ⟨hl,hr,hspan⟩ := he
  refine ⟨hl,hr,hspan,?_,?_,?_⟩
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)) (by positivity)
  · change (x-l)*(r-x)/(2*h^2) ≤ 2*L^2
    apply (div_le_iff₀ (by positivity)).mpr
    have Hs := mul_self_le_mul_self (sub_nonneg.mpr (hl.trans hr)) hspan
    nlinarith only [Hs,sq_nonneg ((x-l)-(r-x))]
  · intro E hE
    unfold physicalKSFootError
    rw [Set.projIcc_of_mem hac ht]
    change |if l < r then _ else _| ≤ E
    split_ifs with hlt
    · let w := (x-l)/(r-l)
      have h₀ : 0 ≤ w := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hlt.le)
      have h₁ : w ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr h₁),abs_of_nonneg h₀]
      exact (add_le_add (mul_le_mul_of_nonneg_left (hE l ⟨le_rfl,hlt.le⟩) (sub_nonneg.mpr h₁))
        (mul_le_mul_of_nonneg_left (hE r ⟨hlt.le,le_rfl⟩) h₀)).trans_eq (by ring)
    · exact hE x ⟨hl,hr⟩

end KS.Stability
