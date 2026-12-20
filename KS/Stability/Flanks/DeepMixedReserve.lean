import KS.Stability.Reverse.JointProtectedMixedCoefficients
import KS.Stability.Reverse.ProtectedDeepCoefficient
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Uniformly on the original fully deep receiver, any fixed mixed flux
coefficient can be paid while retaining a quantitative depth reserve. -/
theorem macro_flank_deep_mixed_reserve {κ α c σ g C₄ C₂ : ℝ} (ha : 0<α) (hg : 0<g ∧ g<1)
    (gap : 2*κ<α) (power : 0<4/3-α-2*κ) (c₁ : α+2*κ<4*c/3) (σ₁ : α+2*κ+8*c<27*σ)
    (h₄ : 0≤C₄) (h₂ : 0≤C₂) :
    ∃ m : ℝ,1<m ∧ ∀ (V₀ : ℝ) (n : ℕ) (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    (j : Fin (n+1)→PhysicalFiniteHeightLayer φ hφ) (t l r : ℝ),let V:=scaleAmplitude V₀ g n
    1≤V₀ → m≤V → l≤r → 0<t → (∀ i,t∈Icc (j i).a (j i).b) →
    (∀ i x,x∈Icc l r → x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈
      Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ))) →
    (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+α))) →
    (∀ i,((j i).L:ℝ)≤scaleAmplitude V₀ g i.val) → (∀ i,1≤(j i).age) → ((j (Fin.last n)).L:ℝ)=V →
    (∀ x∈Ioo l r,∃ v,ProtectedActualFootPast φ hφ v t x V) →
    (∀ x∈Ioo l r,(j (Fin.last n)).age*V^(2-κ)/2≤(j (Fin.last n)).bareObservation 0 0 t x) →
    let A:=deriv (fun x=>∑ i,(j i).observe 0 0 x t)
    let Δ:=fun x=>∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
    let G:=fun x=>∑ i,(j i).θ/2*(j i).observedGeometry 0 0 t x
    ∀ᵐ x ∂volume,x∈Ioo l r → C₄*(A x)^4+C₂*(deriv A x)^2-Δ x/4-G x≤
      -(Δ x/16)-V^(4/3-α-2*κ)/256 := by
  obtain ⟨Q,q1,jets⟩:=physicalKS_four_local_jets_of_amplitude_protected_past
  obtain ⟨k,hk,C⟩:=reverse_joint_protected_mixed_coefficients ha hg h₄ h₂ (zero_le_one.trans q1)
  obtain ⟨s,hs,D⟩:=reverse_protected_deep_coefficient α κ c σ g ha hg power c₁ gap σ₁
  obtain ⟨z,large⟩:=Filter.eventually_atTop.1 ((tendsto_rpow_atTop (sub_pos.mpr gap)).eventually (eventually_ge_atTop (256*C₂*(Q+1)^2)))
  refine ⟨max k (max s z),hk.trans_le (le_max_left ..),?_⟩
  intro V₀ n φ hφ j t l r V h0 active lr ht ts buf wt len ages last past deep A Δ G
  have kv : k≤V:=(le_max_left ..).trans active
  have sv : s≤V:=(le_max_left ..).trans ((le_max_right ..).trans active)
  have zv : z≤V:=(le_max_right ..).trans ((le_max_right ..).trans active)
  have vp:=zero_lt_one.trans (hk.trans_le kv)
  have pre:=scaleAmplitude_prefix_ge h0 hg kv
  have θ (i : Fin (n+1)) : 0≤(j i).θ:=by rw [wt];exact Real.rpow_nonneg ((zero_le_one.trans hk.le).trans (pre _ (Nat.le_of_lt_succ i.isLt))) _
  have ge (i : Fin (n+1)) (x : ℝ) : 0≤(j i).θ/2*(j i).observedGeometry 0 0 t x:=by
    apply mul_nonneg (div_nonneg (θ i) (by norm_num))
    have rad (f : ℝ×ℝ→ℝ) (v : ℝ) (z : ℝ×ℝ) : 0≤gapRayLength f v z:=Real.sSup_nonneg' ⟨0,Or.inl rfl,le_refl 0⟩
    unfold PhysicalFiniteHeightLayer.observedGeometry finiteClippedEnvelopeGeometry
    exact div_nonneg (mul_nonneg (rad _ _ _) (rad _ _ _)) (by positivity)
  have G₀ (x : ℝ) : (j (Fin.last n)).θ/2*(j (Fin.last n)).observedGeometry 0 0 t x≤G x:=
    Finset.single_le_sum (f:=fun i=>(j i).θ/2*(j i).observedGeometry 0 0 t x) (fun i _=>ge i x) (Finset.mem_univ _)
  have raw (x : ℝ) (hx : x∈Ioo l r) : |deriv (physicalKSHeightSlope φ hφ t) (x+0*(t-0))|≤Q*V^(4/3:ℝ):=by
    obtain ⟨v,hV,hP,hC⟩:=past x hx
    simpa only [zero_mul,add_zero,iteratedDeriv_one,Nat.cast_one,show (1+1/3:ℝ)=4/3 by norm_num] using jets φ hφ v t x V hV hP hC 1 (by decide)
  have co:=C V₀ n φ hφ j h0 kv wt len ht lr ts buf ages raw
  have dep:=D V₀ n φ hφ t j 0 0 l r h0 sv lr ht ts buf wt len ages last (by simpa only [zero_mul,add_zero] using past) deep
  have pow:=mul_le_mul_of_nonneg_right (large V zv) (Real.rpow_nonneg vp.le (4/3-2*α))
  rw [←Real.rpow_add vp,show α-2*κ+(4/3-2*α)=4/3-α-2*κ by ring] at pow
  filter_upwards [co,dep] with x co dep
  intro h
  have a:=co h
  have b:=dep h
  change C₄*(A x)^4+C₂*(deriv A x)^2≤Δ x/16+C₂*(Q+1)^2*V^(4/3-2*α) at a
  change -(Δ x/4)-G x+(513*(A x)^4+34*(deriv A x)^2)≤ -(Δ x/8)-(G x-(j (Fin.last n)).θ/2*(j (Fin.last n)).observedGeometry 0 0 t x)-V^(4/3-α-2*κ)/128 at b
  linarith only [a,b,pow,G₀ x,sq_nonneg (deriv A x),sq_nonneg ((A x)^2)]
end KS.Stability

