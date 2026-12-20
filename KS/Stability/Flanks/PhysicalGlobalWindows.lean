import KS.Stability.Flanks.PhysicalClusterStartup
import KS.Stability.Flanks.GlobalWindowGap
open Set Filter MeasureTheory SchwartzMap
namespace KS.Stability

/-- All globally isolated coarse marks which reach the inner travelling
patch are covered. Their entire assigned window has genuine separation
from every coarse mark, at the same startup cost. -/
theorem macro_flank_physical_global_windows :
    ∃ B : ℝ,1≤B ∧ ∀ᶠ V : ℝ in atTop,
    let h:=(V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)
    let T:=h*V^(1/6000:ℝ)
    let W:=h*V*V^(1/12000:ℝ)
    let step:=T*V^(1-1/12000:ℝ)
    ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {d α : ℝ},1≤d →
    ∀ p : HLProtectedReceiver φ hφ V d α,∀ t∈Icc p.start p.finish,∀ x,|x-p.center t|≤3*p.width →
    let S:=2*T
    let j:=p.layer
    let s:=t-S
    let L:=j.u+2*j.age*V
    let U:=j.v-2*j.age*V
    let H:=fun q=>physicalKSGalileanHeight φ hφ j.speed j.epoch (s+q)
    let I₀:=Finset.Icc ⌈L/step⌉ ⌊U/step⌋
    ∀ (m : ℕ),V^(1/24000:ℝ)/2≤(m:ℝ) → ∀ (Y : ℤ→ℝ→ℝ),
    (∀ i∈I₀,Y i 0=(i:ℝ)*step ∧ AbsolutelyContinuousOnInterval (Y i) 0 S ∧
      (∀ u∈Icc 0 S,∀ v∈Icc 0 S,|Y i u-Y i v|≤V*|u-v|) ∧ actualFiniteMarkerVelocity H j.u j.v h S (Y i)) →
    ∀ c C : ℝ,0≤C →
    ∃ (F : Finset (ℤ×ℤ)) (I : {p // p∈F}→Finset ℕ) (l r : {p // p∈F}→ℕ→ℝ),
    ((∑ p,(I p).card):ℝ)*(V^2*W)≤12*(1+4*(C+9))*T*V^(3-1/24000:ℝ) ∧
    (∀ p,∀ i∈I p,∀ j∈I p,i<j → r p i≤l p j) ∧
    ∀ q∈Icc T S,∀ i∈I₀,i%(m:ℤ)=0 → |Y i q-c|≤C*(V*T) →
    (∀ k∈I₀,k%(m:ℤ)=0 → Y k q=Y i q ∨ 4*W≤|Y k q-Y i q|) →
    ∃ (p : {p // p∈F}) (n : ℕ),n∈I p ∧ q∈Icc (l p n) (r p n) ∧
      let j:=p.val.1*(m:ℤ)
      j∈I₀ ∧ j%(m:ℤ)=0 ∧ Y j q=Y i q ∧ T≤l p n ∧ r p n≤S ∧
      ∀ u∈Icc (l p n) (r p n),∀ k∈I₀,k%(m:ℤ)=0 → Y k u=Y j u ∨ 3*W< |Y k u-Y j u| := by
  obtain ⟨B,hB,src⟩:=macro_flank_physical_cluster_startup
  refine ⟨B,hB,?_⟩
  filter_upwards [src,eventually_ge_atTop (1:ℝ)] with V physical V1
  intro h T W step φ hφ d α d1 p t ht x hx S j s L U H I₀ m ml Y grid c C Cp
  have vp:=zero_lt_one.trans_le V1
  have hp : 0<h:=by dsimp only [h];positivity
  have tp : 0<T:=by dsimp only [T];positivity
  have width : W≤V*T:=by
    have H:=Real.rpow_le_rpow_of_exponent_le V1 (by norm_num : (1/12000:ℝ)≤1/6000)
    dsimp only [W,T]
    nlinarith only [mul_le_mul_of_nonneg_left H (mul_pos hp vp).le]
  let ds:=(m:ℝ)*step
  let J:=(Finset.Icc ⌈(c-(C+9)*(V*T))/ds⌉ ⌊(c+(C+9)*(V*T))/ds⌋).filter (fun k=>k*(m:ℤ)∈I₀)
  let Z:=fun k=>Y (k*(m:ℤ))
  have gp (i : ℤ) (ii : i∈I₀) : Y i 0=(i:ℝ)*step ∧ ∀ u∈Icc 0 (2*T),|Y i u-Y i 0|≤V*u:=by
    refine ⟨(grid i ii).1,?_⟩
    intro u hu
    simpa only [sub_zero,abs_of_nonneg hu.1] using (grid i ii).2.2.1 u hu 0 ⟨le_rfl,by change 0≤2*T;positivity⟩
  obtain ⟨F,I,l,r,pay,win,disj,cover⟩:=physical d1 p t ht x hx m ml Y grid c (C+9) (by linarith)
  refine ⟨F,I,l,r,pay,disj,?_⟩
  intro q hq i ii div core iso
  have qall : q∈Icc 0 (2*T):=⟨tp.le.trans hq.1,hq.2⟩
  obtain ⟨a,ha⟩:=Int.dvd_of_emod_eq_zero div
  have eq : a*(m:ℤ)=i:=by simpa only [mul_comm] using ha.symm
  have inside : a∈J:=(macro_flank_exterior_room V1 tp Cp width m ml I₀ Y gp i ii q qall core).1 a eq
  have gap (k : ℤ) (hk : k∈J) : Z k q=Z a q ∨ 4*W≤|Z k q-Z a q|:=by
    dsimp only [Z];rw [eq]
    exact iso _ (Finset.mem_filter.mp hk).2 (by simp)
  obtain ⟨P,n,hn,now,center⟩:=cover q hq a inside gap
  have atq : Z P.val.1 q=Y i q:=by change Z P.val.1 q=Z a q at center;simpa only [Z,eq] using center
  obtain ⟨left,_,cell⟩:=win P
  obtain ⟨start,_,stop,all⟩:=cell n hn
  refine ⟨P,n,hn,now,(Finset.mem_filter.mp left).2,by simp,atq,start,stop,?_⟩
  intro u hu
  obtain ⟨same,out⟩:=all u hu
  exact macro_flank_global_window_gap V1 tp Cp width m ml I₀ Y gp _ _ left q qall
    (by change |Z P.val.1 q-c|≤_;rwa [atq]) u ⟨tp.le.trans (start.trans hu.1),hu.2.trans stop⟩ same out
end KS.Stability
