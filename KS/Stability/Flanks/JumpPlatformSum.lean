import KS.Stability.Flanks.JumpVarianceSum
open Set Filter MeasureTheory SchwartzMap Finset
namespace KS.Stability

noncomputable def macroFlankVarianceIntegral {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ}
    (j:PhysicalFiniteHeightLayer φ hφ) (Y m:ℝ→ℝ) (s l u V h rad sign:ℝ) : ℝ :=
  if ab:s+l≤s+u then
    ∫ τ in (s+l)..(s+u),∫ x in (j.u+9*h*V)..(j.v-9*h*V),
      deepWingAsymmetricCutoff (8*h*V) (3*rad/5)
        (sign*(x-Y ((projIcc (s+l) (s+u) ab τ)-s)))*
        (physicalKSGalileanVelocity φ hφ j.speed j.epoch τ x-m τ)^2
  else 0

def MacroFlankPlatform {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ}
    (j:PhysicalFiniteHeightLayer φ hφ) (Y m:ℝ→ℝ) (s l u h rad sign:ℝ) : Prop :=
  Measurable m ∧ ∀ τ∈Icc (s+l) (s+u),m τ=deriv
    (twoFootEnvelopeIn (physicalKSGalileanHeight φ hφ j.speed j.epoch τ) h j.u j.v)
    (Y (τ-s)+sign*rad)

theorem macro_flank_sum_live_platforms {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ}
    (j:PhysicalFiniteHeightLayer φ hφ) {ι:Type*} [Fintype ι] (I:ι→Finset ℕ)
    (Y:ι→ℝ→ℝ) (l u:ι→ℕ→ℝ) {s V h T rad B C:ℝ} (vp:0<V) (tp:0≤T) (bp:0≤B)
    (window:∀ i,∀ n∈I i,∃ lu:l i n≤u i n,MacroFlankWindowVariance j (Y i) s (l i n) (u i n) V h T rad B lu)
    (count:((∑ i,(I i).card):ℝ)*(V^2*rad)≤12*(1+4*(C+9))*T*V^(3-1/24000:ℝ)) :
    ∃ m:ι→ℕ→Bool→ℝ→ℝ,
    (∀ i,∀ n∈I i,∀ side:Bool,MacroFlankPlatform j (Y i) (m i n side) s (l i n) (u i n) h rad (if side then 1 else -1) ∧
      MacroFlankPlatformRegular j (Y i) (m i n side) s (l i n) (u i n) V h rad (if side then 1 else -1) ∧
      macroFlankVarianceIntegral j (Y i) (m i n side) s (l i n) (u i n) V h rad (if side then 1 else -1)
        ≤B*T*rad*V^(2-2/24000:ℝ)) ∧
    (∑ i,∑ n∈I i,(macroFlankVarianceIntegral j (Y i) (m i n true) s (l i n) (u i n) V h rad 1+
      macroFlankVarianceIntegral j (Y i) (m i n false) s (l i n) (u i n) V h rad (-1)))
        ≤24*(1+4*(C+9))*B*T^2*V^(3-3/24000:ℝ) := by
  classical
  let P:=fun i n (side:Bool) (m:ℝ→ℝ)=>MacroFlankPlatform j (Y i) m s (l i n) (u i n) h rad (if side then 1 else -1) ∧
      MacroFlankPlatformRegular j (Y i) m s (l i n) (u i n) V h rad (if side then 1 else -1) ∧
      macroFlankVarianceIntegral j (Y i) m s (l i n) (u i n) V h rad (if side then 1 else -1)≤B*T*rad*V^(2-2/24000:ℝ)
  have every (i:ι) (n:ℕ) (side:Bool):∃ m:ℝ→ℝ,n∈I i → P i n side m := by
    by_cases hn:n∈I i
    · obtain ⟨lu,H⟩:=window i n hn
      let sign:ℝ:=if side then 1 else -1
      obtain ⟨m,mm,anchor,reg,Q⟩:=H sign (by cases side <;> norm_num [sign])
      refine ⟨m,fun _=>⟨⟨mm,anchor⟩,reg,?_⟩⟩
      change macroFlankVarianceIntegral j (Y i) m s (l i n) (u i n) V h rad sign≤_
      rw [macroFlankVarianceIntegral,dite_eq_left (show s+l i n≤s+u i n by linarith)]
      exact Q
    · exact ⟨0,fun h=>(hn h).elim⟩
  choose m H using every
  refine ⟨m,fun i n hn side=>H i n side hn,?_⟩
  let Q:=fun i n (side:Bool)=>macroFlankVarianceIntegral j (Y i) (m i n side) s (l i n) (u i n) V h rad (if side then 1 else -1)
  exact (macro_flank_sum_two_wings I Q _ (fun i n hn side=>(H i n side hn).2.2)).trans
    (macro_flank_sum_variance_budget vp tp bp count)

end KS.Stability
