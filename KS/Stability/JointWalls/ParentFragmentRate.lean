import KS.Stability.JointWalls.WeightedStoppedRate
open Set Filter MeasureTheory
namespace KS.Stability
/-- The parent pays its Schur logarithm, one true added-layer exit,
and one unfinished child fragment, each divided by the full parent age. -/
theorem joint_wall_parent_fragment_rate_chain (n : ℕ) (V b : ℕ → ℝ)
    (m g d κ α ct P K rough : ℝ) (hm : 1<m) (hg : 0<g ∧ g<1)
    (hκ : 0≤κ) (hα : 0≤α) (ctpos : 0<ct) (_hP : 0≤P) (_hK : 0≤K) (hR : 0≤rough)
    (budget : 4+κ<d*g) (active : ∀ i<n,m≤V i) (next : ∀ i<n,V (i+1)=(V i)^(1-g))
    (loss : ∀ i<n,let v := V (i+1)
      let H := ct*(V i)^(d-κ)
      let h := ct*v^(d-κ)
      b i*H≤b (i+1)*H+Real.log (9+432*P*K)+v^(d+4/3-α)/4+rough*(V i)^(4/3:ℝ)*h) :
    let C := max (Real.log (9+432*P*K)/ct) (max (1/(4*ct)) rough)
    let ε := min (d-κ) (min (g*d-κ-(1-g)*(4/3-α)) (g*(d-κ)-4/3))
    b 0≤b n+(3*C)*m^(-ε)/(1-m^(-ε*g)) := by
  intro C ε
  have C₁ : Real.log (9+432*P*K)/ct≤C := le_max_left ..
  have C₂ : 1/(4*ct)≤C := (le_max_left ..).trans (le_max_right ..)
  have C₃ : rough≤C := (le_max_right ..).trans (le_max_right ..)
  apply stopped_scale_parent_cost_chain_bound_first_stop n V b hm hg hκ hα (hR.trans C₃) budget active next
  intro i hi
  let v := V i
  have v1 : 1≤v := hm.le.trans (active i hi)
  have v0 := zero_lt_one.trans_le v1
  let q := d-κ
  let Q := ct*v^q
  have H0 : 0<Q := mul_pos ctpos (Real.rpow_pos_of_pos v0 _)
  let a := Real.log (9+432*P*K)
  let b₁ := v^(-(g*d-κ-(1-g)*(4/3-α)))
  let b₂ := v^(-(g*(d-κ)-4/3))
  have pow1 : b₁*v^q=(V (i+1))^(d+4/3-α) := by
    rw [next i hi,←Real.rpow_mul v0.le]
    dsimp only [b₁,q]
    rw [←Real.rpow_add v0]
    congr 1;ring
  have p2 : v^(4/3:ℝ)*(V (i+1))^q≤b₂*v^q := by
    rw [next i hi,←Real.rpow_mul v0.le]
    dsimp only [b₂]
    rw [←Real.rpow_add v0,←Real.rpow_add v0]
    apply le_of_eq
    congr 1;ring
  have Cq (x : ℝ) (hx : 0≤x) : 0≤v^x := Real.rpow_nonneg v0.le _
  have x0 := mul_le_mul_of_nonneg_right C₁ (Real.rpow_nonneg v0.le (-q))
  have x1 := mul_le_mul_of_nonneg_right C₂ (Real.rpow_nonneg v0.le (-(g*d-κ-(1-g)*(4/3-α))))
  have x2 := mul_le_mul_of_nonneg_right C₃ (Real.rpow_nonneg v0.le (-(g*(d-κ)-4/3)))
  have cn := (add_le_add (add_le_add x0 x1) x2)
  change a/ct*v^(-q)+1/(4*ct)*b₁+rough*b₂≤C*v^(-q)+C*b₁+C*b₂ at cn
  have base : a/ct*v^(-q)*Q=a := by
    dsimp only [Q]
    rw [Real.rpow_neg v0.le]
    field_simp [ctpos.ne',(Real.rpow_pos_of_pos v0 q).ne']
  have storage : 1/(4*ct)*b₁*Q=(V (i+1))^(d+4/3-α)/4 := by
    rw [←pow1]
    dsimp only [Q]
    field_simp [ctpos.ne']
  have fragment := mul_le_mul_of_nonneg_left p2 (mul_nonneg hR ctpos.le)
  have pay := loss i hi
  change b i*Q≤b (i+1)*Q+a+(V (i+1))^(d+4/3-α)/4+rough*v^(4/3:ℝ)*(ct*(V (i+1))^q) at pay
  have paid : b i≤b (i+1)+(a/ct*v^(-q)+1/(4*ct)*b₁+rough*b₂) := by
    apply (mul_le_mul_iff_left₀ H0).mp
    rw [add_mul,add_mul,add_mul,base,storage]
    dsimp only [Q]
    nlinarith only [pay,fragment]
  change b i≤b (i+1)+C*(v^(-q)+b₁+b₂)
  nlinarith only [paid,cn]
end KS.Stability
