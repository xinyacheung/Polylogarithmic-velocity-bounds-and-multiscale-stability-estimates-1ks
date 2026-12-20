import KS.Stability.Flanks.DeepMixedReserve
import KS.Stability.Flanks.IntegrateMixedReserve
import KS.Stability.Flanks.ScaledLinearReserve
import KS.Stability.Flanks.ReceiverAncestorPrice
import KS.Stability.JointWalls.TrueFootCharge
import KS.Stability.JointWalls.PhysicalReceiverWindow
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem macro_flank_localized_ancestor_reserve {κ d α C₄ C₂ : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤d) (budget : 4+κ<d*(κ/2000)) (ha : 0<α) (gap : 2*κ<α) (power : 0<4/3-α-2*κ)
    (p₄ : 0≤C₄) (p₂ : 0≤C₂) (L : ℝ) (L4 : 16≤L) :
    ∃ m : ℝ,1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (V₀ : ℝ) (n : ℕ),let amps:=scaleAmplitude V₀ (κ/2000)
    let V:=amps n
    1≤V₀ → m≤V → ∀ (w : JointWallPhysicalReceiverWindow φ hφ amps n d α)
    (t : ℝ),t∈Ioo w.a w.b →
    let l:=w.L t
    let r:=l+w.D t
    let j:=fun i=>(w.history i).layer
    (∀ x∈Ioo l r,(j (Fin.last n)).age*V^(2-κ)/2≤(j (Fin.last n)).bareObservation 0 0 t x) →
    ∀ Y : ℝ→ℝ,(∀ x,x∉Ioo l r → Y x=0 ∧ deriv Y x=0) →
    Differentiable ℝ Y → (∀ᵐ x ∂volume,DifferentiableAt ℝ (deriv Y) x) →
    (∀ a b,AbsolutelyContinuousOnInterval Y a b) → (∀ a b,AbsolutelyContinuousOnInterval (deriv Y) a b) →
    MemLp Y 2 volume → MemLp (deriv Y) 2 volume → MemLp (deriv (deriv Y)) 2 volume →
    let A:=deriv (fun x=>∑ i,(j i).observe 0 0 x t)
    let U:=physicalKSHeightSlope φ hφ t
    C₄*(∫ x,(A x^2*Y x)^2)+C₂*(∫ x,(deriv A x*Y x)^2)+
      (∫ x,physicalFiniteSignedWeakPressure j 0 0 (t,x)*(Y x)^2)-(∫ x,deriv U x*(Y x)^2)/2≤
      (∫ x,(deriv (deriv Y) x)^2)/(16*L)-(3*V^(4/3-α-2*κ)/1024)*(∫ x,(Y x)^2) := by
  have hg : 0<κ/2000 ∧ κ/2000<1:=⟨by positivity,by linarith only [hk₁]⟩
  obtain ⟨k,hk',reserve⟩:=macro_flank_deep_mixed_reserve (c:=1) (σ:=1) ha hg gap power
    (by linarith only [power]) (by linarith only [power]) p₄ p₂
  obtain ⟨s,_,lin⟩:=macro_flank_scaled_linear_reserve ha hg gap power L (by linarith only [L4])
  obtain ⟨u,_,foot⟩:=joint_wall_true_foot_charge ha hg
  obtain ⟨E,ep,feet⟩:=finite_HL_uniform_ancestor_foot_source hk hk₁ D1 budget
  obtain ⟨cut,large⟩:=Filter.eventually_atTop.1 ((tendsto_rpow_atTop power).eventually (eventually_ge_atTop (8192*E)))
  refine ⟨max k (max s (max u cut)),hk'.trans_le (le_max_left ..),?_⟩
  intro φ hφ V₀ n amps V h0 active w t ht l r j deep Y off dy dz ac ac₁ N N₁ N₂ A U
  have kv : k≤V:=(le_max_left ..).trans active
  have sv : s≤V:=(le_max_left ..).trans ((le_max_right ..).trans active)
  have uv : u≤V:=(le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans active))
  have cv : cut≤V:=(le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans active))
  have V1:=hk'.le.trans kv
  have vp:=zero_lt_one.trans_le V1
  have amp (i : Fin (n+1)) : 1≤amps i.val:=Real.one_le_rpow h0 (pow_nonneg (by linarith only [hk₁]) _)
  have age (i : Fin (n+1)) : 1≤(j i).age:=by rw [(w.history i).age];exact Real.one_le_rpow (amp i) (zero_le_one.trans D1)
  have wt (i : Fin (n+1)) : (j i).θ=(amps i.val)^(-(2/3+α)):=by rw [(w.history i).weight];congr 1;ring
  have cap (i : Fin (n+1)) : ((j i).L:ℝ)≤amps i.val:=(w.history i).amplitude.le
  have hc:=mem_Icc_of_Ioo ht
  have tp:=w.start.trans_le hc.1
  have lr : l≤r:=le_add_of_nonneg_right (w.wide t hc).le
  have point (i : Fin (n+1)) (x : ℝ) (hx : x∈Icc l r):=finite_HL_receiver_point_data (w.history i) (amp i) (w.time i hc) (w.space i t hc x hx)
  have tl (i : Fin (n+1)) : t∈Icc (j i).a (j i).b:=(point i l ⟨le_rfl,lr⟩).1
  have buf (i : Fin (n+1)) (x : ℝ) (hx : x∈Icc l r) :
      x+0*(t-0)-(j i).speed*(t-(j i).epoch)∈Ioo ((j i).u+4*(j i).age*((j i).L:ℝ)) ((j i).v-4*(j i).age*((j i).L:ℝ)):=by
    obtain ⟨lo,hi⟩:=(point i x hx).2.1
    have pos:=mul_nonneg (zero_le_one.trans (age i)) (j i).L.coe_nonneg
    simp only [zero_mul,add_zero]
    constructor <;> linarith only [lo,hi,pos]
  have past (x : ℝ) (hx : x∈Ioo l r) : ∃ v,ProtectedActualFootPast φ hφ v t x V:=
    ⟨_,(point (Fin.last n) x (mem_Icc_of_Ioo hx)).2.2.1⟩
  let Δ:=fun x=>∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 t) x)^2
  let G:=fun x=>∑ i,(j i).θ/2*(j i).observedGeometry 0 0 t x
  let F:=fun x=>∑ i,(j i).θ/2*(j i).observedFootError 0 0 (t,x)
  let e:=physicalKSHeightLinearTerm φ hφ t
  let Θ:=∑ i,(j i).θ
  let M:=∫ x,(Y x)^2
  let curv:=∫ x,(deriv (deriv Y) x)^2
  let P:=V^(4/3-α-2*κ)
  have pp : 0≤P:=Real.rpow_nonneg vp.le _
  have Mp : 0≤M:=integral_nonneg (fun _=>sq_nonneg _)
  have out (x : ℝ) (hx : x∉Ioo l r) := (off x hx).1
  have src:=foot V₀ n φ hφ j t l (w.D t) E Y N out h0 uv ep wt cap (by
    intro x hx i
    have H:=feet (w.history i) (amp i) t (w.time i hc) x (w.space i t hc x (mem_Icc_of_Ioo hx))
    exact ⟨H _ (by simp [j]),H _ (by simp [j])⟩)
  have split:=(joint_wall_pressure_split_of_integrable j t l (w.D t) tp tl Y N out src.1).2
  have geo:=reserve V₀ n φ hφ j t l r h0 kv lr tp tl buf wt cap age (w.history (Fin.last n)).amplitude past deep
  obtain ⟨iG,_,iΔ⟩:=reverse_material_slice_integrable j t (Fin.last n) tl Y N
  have kill:=macro_flank_integrate_mixed_reserve p₄ p₂ (A:=A) (D:=Δ) (G₀:=G) (measurable_deriv _) N iΔ iG
    (k:=P/256) (by positivity) (by
      filter_upwards [geo] with x hx
      by_cases h : x∈Ioo l r
      · have H:=hx h
        change C₄*(A x)^4+C₂*(deriv A x)^2-Δ x/4-G x≤ -(Δ x/16)-P/256 at H
        exact mul_le_mul_of_nonneg_right (by linarith only [H]) (sq_nonneg _)
      · simp [out x h])
  have paid:=lin V₀ n φ hφ j t Y tp h0 sv wt cap (.of_forall (fun x hit=>by
    by_cases h : x∈Ioo l r
    · exact past x h
    · exact False.elim (hit.elim (fun q=>q (off x h).1) (fun q=>q (off x h).2)))) dy dz ac ac₁ N N₁ N₂
  have Lp : 0<L:=by linarith only [L4]
  have lin' : -(Θ/2)*(∫ x,e x*(Y x)^2)≤curv/(16*L)+P/4096*M:=by
    apply (le_of_mul_le_mul_left (a:=L) _ Lp)
    have h : L*(curv/(16*L))=curv/16:=by field_simp
    have mass : (P/256)*M≤L*(P/4096*M):=by nlinarith only [mul_le_mul_of_nonneg_right L4 (mul_nonneg (div_nonneg pp (by norm_num : (0:ℝ)≤4096)) Mp)]
    change -((L*Θ)/2)*(∫ x,e x*(Y x)^2)≤curv/16+P/256*M at paid
    rw [mul_add,h]
    linarith only [paid,mass]
  have fe:=src.2
  change (∫ x,F x*(Y x)^2)≤E*V^(-2/3-α)*M at fe
  have z:=Real.rpow_le_one_of_one_le_of_nonpos V1 (show -2/3-α≤0 by linarith only [ha])
  have fee : E*V^(-2/3-α)*M≤P/8192*M:=mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left z ep,large V cv]) Mp
  have i0 : 0≤∫ x,Δ x*(Y x)^2:=integral_nonneg (fun x=>mul_nonneg (Finset.sum_nonneg (fun i _=>mul_nonneg
    (show 0≤(j i).θ by rw [wt];exact Real.rpow_nonneg (zero_le_one.trans (amp i)) _) (sq_nonneg _))) (sq_nonneg _))
  change (∫ x,physicalFiniteSignedWeakPressure j 0 0 (t,x)*(Y x)^2)=(∫ x,deriv U x*(Y x)^2)/2-
    Θ/2*(∫ x,e x*(Y x)^2)+(∫ x,F x*(Y x)^2)-(∫ x,G x*(Y x)^2)-(∫ x,Δ x*(Y x)^2)/4 at split
  change C₄*(∫ x,(A x^2*Y x)^2)+C₂*(∫ x,(deriv A x*Y x)^2)+P/256*M≤(3/16)*(∫ x,Δ x*(Y x)^2)+(∫ x,G x*(Y x)^2) at kill
  change _≤curv/(16*L)-3*P/1024*M
  linarith only [lin',split,kill,fe,fee,i0,mul_nonneg pp Mp]

end KS.Stability

