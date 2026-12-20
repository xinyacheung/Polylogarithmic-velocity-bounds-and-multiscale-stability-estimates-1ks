import KS.Stability.Localization.HeightAscoli
open Set Filter
open scoped Topology BoundedContinuousFunction
namespace KS.Stability

/-- Uniformly protected mesh polygons converge along a common subsequence
to an actual Lipschitz path on the closed physical time window. The
subsequence is independent of every later time or chord test. -/
theorem reverse_joint_local_marker_ascoli (Y : ℕ→ℝ→ℝ) {T M g : ℝ} (tp : 0≤T) (mp : 0≤M)
    (start : ∀ n,Y n 0=g) (lip : ∀ n,∀ t∈Icc 0 T, ∀ s∈Icc 0 T, |Y n t-Y n s|≤M*|t-s|) :
    ∃ (Z : ℝ→ℝ) (k : ℕ→ℕ), StrictMono k ∧ Z 0=g ∧
      (∀ t∈Icc 0 T,∀ s∈Icc 0 T, |Z t-Z s|≤M*|t-s|) ∧
      (∀ t∈Icc 0 T,Tendsto (fun n => Y (k n) t) atTop (𝓝 (Z t))) := by
  let I := Icc (0:ℝ) T
  let o : I := ⟨0,le_rfl,tp⟩
  let V := fun n (s : I) => Y n s-g
  have diam (s : I) : dist s o≤T := by
    change |(s:ℝ)-0|≤T
    rw [sub_zero,abs_of_nonneg s.property.1]; exact s.property.2
  obtain ⟨L,k,km,con⟩ := local_height_ascoli o V 0 T le_rfl diam
    (fun n => by dsimp [o,V]; rw [start,sub_self]) (by
      intro ε ep
      refine ⟨M,mp,?_⟩
      intro n x y
      change |(Y n x-g)-(Y n y-g)|≤ε+M*|(x:ℝ)-y|+Real.sqrt _*0
      rw [sub_sub_sub_cancel_right,mul_zero,add_zero]
      linarith only [lip n x x.property y y.property,ep])
  let Z := fun t : ℝ => L (projIcc 0 T tp t)+g
  have fc (x : ℝ) (hx : x∈I) : Tendsto (fun n => Y (k n) x) atTop (𝓝 (Z x)) := by
    have H := (con.tendsto_at (⟨x,hx⟩ : I)).add_const g
    dsimp only [Z]
    rw [projIcc_of_mem tp hx]
    simpa only [V,Function.comp_apply,sub_add_cancel] using H
  have same := tendsto_nhds_unique (fc 0 o.property)
    (show Tendsto (fun n => Y (k n) 0) atTop (𝓝 g) by simpa only [start] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => g) atTop (𝓝 g)))
  refine ⟨Z,k,km,same,?_,fc⟩
  intro t ht s hs
  exact le_of_tendsto_of_tendsto' (((fc t ht).sub (fc s hs)).abs) tendsto_const_nhds
    (fun n => lip (k n) t ht s hs)

end KS.Stability


