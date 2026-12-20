import KS.Stability.Localization.HeightPhysicalRayUpper
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology
namespace KS.Stability
/-- The subsolution action inequality of the true limiting height along
a physical interior segment, using only two endpoint traces. -/
theorem local_height_limit_ray_upper (φ : ℕ → H1) (realφ : ∀ n,star (h1ToL2 (φ n))=h1ToL2 (φ n))
    (p epoch x₀ r L : ℕ → ℝ) (a t₀ t₁ y v M F₁₀ : ℝ) (_hM : 0≤M)
    (lp : ∀ n,0<L n) (aa : a<t₀) (tt : t₀≤t₁) (pos : ∀ n,0<epoch n+(r n)^4*(L n*a))
    (nv : Tendsto (fun n => ((L n)^3)⁻¹) atTop (𝓝 0))
    (et : Tendsto (fun n => (r n)^2/L n) atTop (𝓝 0)) :
    let c := fun t => y+v*(t-t₀)
    let H := fun n => finiteProtectedHLSlowHeight (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    let U := fun n => finiteProtectedHLSlowVelocity (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
    (∀ t∈Icc t₀ t₁,c t∈Icc (-(1/2):ℝ) (1/2)) →
    (∀ n t,t∈Icc t₀ t₁ → (∫ x in (-1:ℝ)..1,(U n t x)^2)≤M) →
    Tendsto (fun n => H n t₁ (c t₁)-H n t₀ y) atTop (𝓝 F₁₀) →
    F₁₀≤(t₁-t₀)*(v^2/2) := by
  intro c H U box mass lim
  obtain ⟨C₁,C₃,_,_,rule⟩ := local_height_physical_ray_upper
  let base := (t₁-t₀)*(v^2/2)
  have bound (δ : ℝ) (hd : 0<δ) (hs : δ≤1/2) : F₁₀≤base+2*Real.sqrt δ*Real.sqrt M := by
    let B := base+2*Real.sqrt δ*Real.sqrt M
    let x := C₃*(2+δ⁻¹*M)/δ^3
    let y' := C₁*(2+δ⁻¹*M)/δ
    have pay := tendsto_const_nhds (x:=B) |>.add (tendsto_const_nhds (x:=t₁-t₀) |>.mul ((nv.mul_const x).add (et.mul_const y')))
    have P := le_of_tendsto_of_tendsto' lim pay (fun n => rule (φ n) (realφ n) (p n) (epoch n) (x₀ n) (r n) (L n)
      a t₀ t₁ y v δ M (lp n) aa tt (pos n) hd (fun t ht => ⟨by linarith only [(box t ht).1,hs],by linarith only [(box t ht).2,hs]⟩) (mass n))
    simpa only [zero_mul,add_zero,mul_zero] using P
  by_contra! h
  let g := fun δ : ℝ => base+2*Real.sqrt δ*Real.sqrt M
  have C : Continuous g := by dsimp [g]; fun_prop
  have gap : 0<F₁₀-base := sub_pos.mpr h
  obtain ⟨d,pd,small⟩ := Metric.continuousAt_iff.mp (C.continuousAt (x:=0)) _ gap
  let δ := min (d/2) (1/2)
  have hd : 0<δ := lt_min (by linarith) (by norm_num)
  have near : δ<d := (min_le_left _ _).trans_lt (by linarith)
  have q := small (x:=δ) (by simpa only [Real.dist_eq,sub_zero,abs_of_pos hd] using near)
  simp only [Real.dist_eq,g,Real.sqrt_zero,mul_zero,zero_mul,add_zero] at q
  linarith only [(le_abs_self _).trans_lt q,bound δ hd (min_le_right _ _)]
end KS.Stability
