import KS.Stability.FiniteIntervals.HLDyadicQuarter
open Set
namespace KS.Stability
/-- The selected common physical births are constructed from one ambient
margin. Only the finite lower comparison is read from the scale cells. -/
theorem finite_HL_dyadic_births (H : ℝ → ℝ → ℝ) (ρ r ε A C a t u v x Q : ℝ) (n : ℕ)
    (hρ : 0<ρ) (hr : ρ≤r) (he : 0<ε) (hA : 0≤A) (hC : 0≤C)
    (rQ : r≤Q) (qQ : ∀ i<n,(2:ℝ)^i*r≤Q)
    (old : a≤t-ρ^3*Q/ε) (space : x∈Ioo (u+(3*Q/ε+2*Q)) (v-(3*Q/ε+2*Q))) :
    let k := (2:ℝ)^((4:ℝ)⁻¹)
    let T := (r/ρ)^((4:ℝ)⁻¹)
    let q := fun i : ℕ => (2:ℝ)^i*r
    let B := fun i : ℕ => T*k^i
    let τ := fun i : ℕ => min ((B i)^5) ((B i)^4/ε)
    let g := fun i : ℕ => t-ρ^4*τ i
    let E := fun i : ℕ => ((1+8*A+2*C)/B i+(1+2*A)*ε)/ρ^3
    (∀ i<n,∀ y∈({x+q i,x+r-q i} : Set ℝ),
      ρ^2*(finiteProtectedHLValue (H (g i)) u v (t-g i) y-H t y)≤
        A*(Real.sqrt (τ i*Real.log (2+τ i))+ε^2*τ i)) →
    (∀ i<n,0≤E i) ∧
    ∀ i<n,∀ y∈({x+q i,x+r-q i} : Set ℝ), ∃ g' e : ℝ, a≤g' ∧ g'<t ∧
      y∈Ioo (u+3*(t-g')/ρ^3+q i) (v-3*(t-g')/ρ^3-q i) ∧
      finiteProtectedHLValue (H g') u v (t-g') y-H t y≤e ∧
      q i/(t-g')+2*(e+C*Real.sqrt (t-g')/ρ^4)/q i≤E i := by
  intro k T q B τ g E lower
  obtain ⟨_,_,quarters⟩ := finite_HL_dyadic_quarter ρ r hρ hr
  have Bi (i : ℕ) : 1≤B i ∧ ρ*(B i)^4=q i := quarters i
  constructor
  · intro i _
    have bp := zero_lt_one.trans_le (Bi i).1
    dsimp only [E]
    positivity
  intro i hi y hy
  obtain ⟨bp,qp⟩ := Bi i
  obtain ⟨ap,τbound,_,_,_⟩ := finite_HL_quarter_age (B i) ε bp he
  change 0<τ i at ap
  have geom : τ i≤q i/(ρ*ε) := by
    rw [←qp,show ρ*B i^4/(ρ*ε)=B i^4/ε by field_simp [hρ.ne',he.ne']]
    exact τbound
  have qr : 0≤q i := by dsimp [q]; exact mul_nonneg (by positivity) (hρ.le.trans hr)
  obtain ⟨ag,gt,_,_,inside⟩ := finite_HL_dyadic_ambient hρ he (hρ.le.trans hr) rQ qr (qQ i hi) ap geom old space
  let e := finiteProtectedHLValue (H (g i)) u v (t-g i) y-H t y
  refine ⟨g i,e,ag,gt,inside y hy,le_rfl,?_⟩
  have pric := finite_HL_quarter_price ρ (B i) ε A C e hρ bp he hA hC (lower i hi y hy)
  have age : t-g i=ρ^4*τ i := by dsimp [g]; ring
  apply (le_div_iff₀ (pow_pos hρ 3)).mpr
  rw [age,←qp,mul_comm _ (ρ^3)]
  exact pric
end KS.Stability
