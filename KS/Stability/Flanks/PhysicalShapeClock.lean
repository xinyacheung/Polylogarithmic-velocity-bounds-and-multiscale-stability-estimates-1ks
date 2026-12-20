import KS.Stability.Flanks.GatedBadTime
open Set MeasureTheory Filter
namespace KS.Stability

/-- At the physical jump and curvature exponents the gated clock pays
the signed pressure reserve for all time on a macro receiver. The
amplitude floor depends on the uniform constants alone. -/
theorem macro_flank_physical_shape_clock (B C₀ : ℝ) (bp : 0≤B) (_cp : 0≤C₀) :
    ∀ᶠ V : ℝ in atTop,∀ {ι : Type*} (I : Finset ι) {a b : ℝ},a≤b →
    ∀ (s f : ι→ℝ) (A D : ι→ℝ→ℝ),
    (∀ i∈I,a≤s i ∧ s i≤f i ∧ f i≤b) →
    let a₀:=V^(1-1/1000000:ℝ)/16
    let G:=fun i t=>macroFlankAmplitudeGate a₀ (A i t)*D i t
    (∀ i∈I,∀ t∈Ioc (s i) (f i),0≤D i t) →
    (∀ i∈I,IntervalIntegrable (G i) volume (s i) (f i)) →
    (∑ i∈I,∫ t in s i..f i,G i t)≤C₀*(b-a)*V^(3-1/28000:ℝ) →
    ∃ shape : Set ℝ,MeasurableSet shape ∧
      B*V^(4/3+4*(7/10000000000):ℝ)*((volume.restrict (Ioc a b)).real shape)≤
        3*(V^(4/3-3/10000000000-2*(1/10000000000):ℝ)/512)/8*(b-a) ∧
      ∀ t,t∉shape → ∀ i∈I,t∈Icc (s i) (f i) → a₀≤A i t →
        D i t<(A i t)^3*V^(-30*(21/20000000):ℝ) := by
  let β:ℝ:=1/28000
  let σ:ℝ:=21/20000000
  let θ:ℝ:=1/1000000
  let X:ℝ:=4/3+4*(7/10000000000)
  let Y:ℝ:=4/3-3/10000000000-2*(1/10000000000)
  let p:=Y-X+β-30*σ-3*θ
  have pp : 0<p:=by norm_num [p,Y,X,β,σ,θ]
  let K:=C₀/(1/16:ℝ)^3
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop pp).eventually (eventually_ge_atTop (4096*B*K))]
    with V V1 high
  intro ι I a b ab s f A D win a₀ G pos ii total
  have vp:=zero_lt_one.trans_le V1
  have floor : (1/16:ℝ)*V^(1-θ)=a₀:=by dsimp only [a₀,θ];ring
  have clock:=macro_flank_gated_bad_time (B:=C₀) (β:=β) (σ:=σ) (θ:=θ) (amp:=(1/16:ℝ)) I V1 (by norm_num) s f A D win
  simp only [floor] at clock
  obtain ⟨shape,sm,mass,out⟩:=clock pos ii total
  refine ⟨shape,sm,?_,out⟩
  have vE : V^p*(V^X*V^(-β+30*σ+3*θ))=V^Y:=by
    rw [←Real.rpow_add vp,←Real.rpow_add vp];congr 1;dsimp only [p];ring
  have price := mul_le_mul_of_nonneg_right high (show 0≤V^X*V^(-β+30*σ+3*θ) by positivity)
  rw [vE] at price
  change _≤K*(b-a)*V^(-β+30*σ+3*θ) at mass
  have paid:=mul_le_mul_of_nonneg_left mass (show 0≤B*V^X by positivity)
  change _≤3*(V^Y/512)/8*(b-a)
  apply paid.trans
  calc
    _ = (4096*B*K*(V^X*V^(-β+30*σ+3*θ)))*((b-a)/4096) := by ring
    _ ≤ V^Y*((b-a)/4096) := mul_le_mul_of_nonneg_right price (div_nonneg (sub_nonneg.mpr ab) (by norm_num))
    _ = (1/4096:ℝ)*(V^Y*(b-a)) := by ring
    _ ≤ (3/4096:ℝ)*(V^Y*(b-a)) := mul_le_mul_of_nonneg_right (by norm_num)
      (mul_nonneg (Real.rpow_nonneg vp.le Y) (sub_nonneg.mpr ab))
    _ = _ := by ring
end KS.Stability
