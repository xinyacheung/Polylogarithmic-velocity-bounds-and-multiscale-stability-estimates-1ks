import KS.Stability.DeepWings.ActualFineGridRange
open Set
namespace KS.Stability

/-- On one physical patch of radius VT₀, all colliding labels, their
whole mature fibre, and all nearby competitors are captured by a fixed
local birth interval. Its size does not grow with the parent age. -/
theorem separated_scale_receiver_local_labels {V T₀ T h rad c o L R : ℝ} (V1 : 1≤V)
    (Tp : 0<T₀) (_t0 : 0≤T) (t2 : T≤2*T₀) (hs : h≤T₀) (rs : rad≤V*T₀) (_LR : L≤R)
    (Y : ℤ→ℝ→ℝ) :
    let u : ℝ:=1/12000
    let step:=T₀*V^(1-u)
    let I:=Finset.Icc ⌈(L-o)/step⌉ ⌊(R-o)/step⌋
    let J:=I ∩ Finset.Icc ⌈((c-10*V*T₀)-o)/step⌉ ⌊((c+10*V*T₀)-o)/step⌋
    (∀ i∈I,|Y i T-(o+(i:ℝ)*step)|≤V*T) →
    (J.card:ℝ)≤21*V^u ∧
    ∀ z,|z-c|≤V*T₀ → ∀ i∈I,|Y i T-z|≤h*V → i∈J ∧
      I.filter (fun k=>Y k T=Y i T)=J.filter (fun k=>Y k T=Y i T) ∧
      ∀ k∈I,|Y k T-Y i T|≤4*rad+2*h*V → k∈J := by
  classical
  intro u step I J disp
  have vp:=zero_lt_one.trans_le V1
  have sp : 0<step:=mul_pos Tp (Real.rpow_pos_of_pos vp _)
  have size:=mul_pos vp Tp
  have width : c-10*V*T₀≤c+10*V*T₀ := by nlinarith only [size]
  obtain ⟨mem,num⟩:=actual_deep_wing_fine_grid_range (o:=o) sp width
  let J₀:=Finset.Icc ⌈(c-10*V*T₀-o)/step⌉ ⌊(c+10*V*T₀-o)/step⌋
  have sub : J⊆J₀:=Finset.inter_subset_right
  have nle : (J.card:ℝ)≤(J₀.card:ℝ):=by exact_mod_cast Finset.card_le_card sub
  have ar : V^u*step=V*T₀:=by dsimp only [step];rw [show V^u*(T₀*V^(1-u))=(V^u*V^(1-u))*T₀ by ring,
    ←Real.rpow_add vp,show u+(1-u)=1 by ring,Real.rpow_one]
  have div : ((c+10*V*T₀)-(c-10*V*T₀))/step=20*V^u := by
    apply (div_eq_iff sp.ne').mpr;rw [mul_assoc 20 (V^u) step,ar];ring
  rw [div] at num
  have vlarge : 1≤V^u := Real.one_le_rpow V1 (by norm_num [u])
  refine ⟨by linarith only [nle,num,vlarge],?_⟩
  intro z zc i hi mark
  have tspan:=mul_le_mul_of_nonneg_left t2 vp.le
  have hspan:=mul_le_mul_of_nonneg_right hs vp.le
  have locate (k : ℤ) (hk : k∈I) (close : |Y k T-Y i T|≤6*V*T₀) : k∈J := by
    refine Finset.mem_inter.mpr ⟨hk,(mem k).mpr ?_⟩
    have d:=abs_le.mp (disp k hk)
    have f:=abs_le.mp close
    have m:=abs_le.mp mark
    have zc':=abs_le.mp zc
    constructor <;> nlinarith only [d.1,d.2,f.1,f.2,m.1,m.2,zc'.1,zc'.2,hspan,tspan]
  have zero : 0≤6*V*T₀:=by positivity
  have base:=locate i hi (by simpa only [sub_self,abs_zero] using zero)
  refine ⟨base,?_,?_⟩
  · ext k
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hk,eq⟩;exact ⟨locate k hk (by rw [eq,sub_self,abs_zero];exact zero),eq⟩
    · rintro ⟨hk,eq⟩;exact ⟨Finset.inter_subset_left hk,eq⟩
  · intro k hk near;apply locate k hk; nlinarith only [near,rs,hspan]

end KS.Stability
