import KS.Stability.Localization.PotentialBarrierMinimum
open Set
namespace KS.Stability
/-- The singular cap is fixed after the witness of a strict sublevel.
This produces an actual compact rectangle on which all comparisons
used by the minimum lemma hold. -/
theorem local_action_truncation (F : ℝ × ℝ → ℝ) (A t l h x s H m : ℝ)
    (_As : A≤s) (st : s<t) (_xin : x∈Icc l h) (cheap : F (s,x)<H)
    (lower : ∀ z∈Icc A t ×ˢ Icc l h,m≤F z)
    (bound : ∀ z∈Icc A t ×ˢ Icc l h,z.1<t → z.1=A ∨ z.2=l ∨ z.2=h →
        H≤F z+(z.2-x)^2/(2*(t-z.1))) :
    ∃ T ε : ℝ,s<T ∧ T<t ∧ 0<ε ∧
      let S := Icc A T ×ˢ Icc l h
      let fee := fun z : ℝ × ℝ => ((z.2-x)^2/2+ε)/(t-z.1)
      F (s,x)+fee (s,x)<H ∧
      ∀ z∈S,z.1=A ∨ z.1=T ∨ z.2=l ∨ z.2=h → H≤F z+fee z := by
  let ε := (H-F (s,x))*(t-s)/2
  have pos : 0<ε := div_pos (mul_pos (sub_pos.mpr cheap) (sub_pos.mpr st)) (by norm_num)
  let N := |H-m|+1
  have np : 0<N := by dsimp [N]; positivity
  let d := min ((t-s)/2) (ε/N)
  have dp : 0<d := lt_min (by linarith only [st]) (div_pos pos np)
  have ds := min_le_left ((t-s)/2) (ε/N)
  have cost : d*N≤ε := (le_div_iff₀ np).mp (min_le_right _ _)
  let T := t-d
  have old : s<T := by dsimp only [T]; change d≤(t-s)/2 at ds; linarith
  have top : T<t := by dsimp [T]; linarith
  refine ⟨T,ε,old,top,pos,?_,?_⟩
  · change F (s,x)+((x-x)^2/2+ε)/(t-s)<H
    simp only [sub_self,zero_pow (by decide : 2≠0),zero_div,zero_add]; dsimp [ε]
    field_simp [ne_of_gt (sub_pos.mpr st)]
    linarith only [cheap]
  · intro z hz edge
    change H≤F z+((z.2-x)^2/2+ε)/(t-z.1)
    have hz' : z∈Icc A t ×ˢ Icc l h := ⟨⟨hz.1.1,hz.1.2.trans top.le⟩,hz.2⟩
    have dt := sub_pos.mpr (lt_of_le_of_lt hz.1.2 top)
    by_cases cap : z.1=T
    · have hden : t-z.1=d := by rw [cap]; dsimp [T]; ring
      rw [hden]
      have hN : H-m≤N := (le_abs_self _).trans (by dsimp [N]; linarith)
      have b : N≤((z.2-x)^2/2+ε)/d := (le_div_iff₀ dp).mpr (by nlinarith only [cost,sq_nonneg (z.2-x)])
      linarith only [hN,b,lower z hz']
    · have e : z.1=A ∨ z.2=l ∨ z.2=h := by tauto
      have base := bound z hz' (sub_pos.mp dt) e
      have cmp : (z.2-x)^2/(2*(t-z.1))≤((z.2-x)^2/2+ε)/(t-z.1) := by
        rw [←div_div]; exact div_le_div_of_nonneg_right (by linarith only [pos]) dt.le
      linarith only [cmp,base]
end KS.Stability
