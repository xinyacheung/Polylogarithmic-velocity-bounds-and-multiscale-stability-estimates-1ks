import KS.Stability.SeparatedScales.ReceiverWeakPatch
import KS.Stability.SeparatedScales.ReceiverWideUnion
open Set MeasureTheory Filter SchwartzMap
namespace KS.Stability

theorem separated_scale_receiver_weak_wide {cW δW : ℝ} (wc : cW≤1/1000000000) (wg : (3/10000000000+2/10000000000:ℝ)<4*cW/3) (wr : cW/3<δW) (wδ : δW≤1/3) (M F ζ : ℝ) (Mp : 0≤M) (Fp : 0≤F) (saving : ζ+(3/10000000000+2/10000000000:ℝ)<1/24000-1/1000000) :
    ∀ᶠ V : ℝ in atTop,
    let r:=V^(-(1/3:ℝ))
    let h:=r^4*V^(3/4:ℝ)
    let T₀:=h*V^((1/2:ℝ)/3000)
    let S:=2*T₀
    let rad:=h*V*V^((1/2:ℝ)/6000)
    let step:=T₀*V^(1-(1/2:ℝ)/6000)
    let A₀:=V^(1-1/1000000:ℝ)/8
    let μ:=(volume : Measure ℝ).restrict (Ioc T₀ S)
    ∃ m : ℕ,0<m ∧ V^(1/24000:ℝ)/2≤(m:ℝ) ∧ (m:ℝ)≤V^(1/24000:ℝ) ∧
    ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {d α : ℝ},1≤d → ∀ p : HLProtectedReceiver φ hφ V d α,
      ∀ t∈Icc p.start p.finish,∀ x,|x-p.center t|≤3*p.width → ∀ o : ℝ,
      let j:=p.layer
      let A:=j.age
      let L:=j.u+2*A*V
      let R:=j.v-2*A*V
      let s:=t-S
      let H:=fun u=>physicalKSGalileanHeight φ hφ j.speed j.epoch (s+u)
      let I:=Finset.Icc ⌈(L-o)/step⌉ ⌊(R-o)/step⌋
      ∃ Y : ℤ→ℝ→ℝ,
        (∀ i : ℤ,o+i*step∈Icc L R → Y i 0=o+i*step ∧ AbsolutelyContinuousOnInterval (Y i) 0 S ∧
          (∀ q∈Icc 0 S,∀ v∈Icc 0 S,|Y i q-Y i v|≤V*|q-v|) ∧ actualFiniteMarkerVelocity H j.u j.v h S (Y i)) ∧
        ∀ c : ℝ,
        ∃ cover : Set ℝ,MeasurableSet cover ∧ F*V^(ζ+(3/10000000000+2/10000000000:ℝ))*μ.real cover≤T₀ ∧
        ∀ q∈Icc T₀ S,q∉cover → ∀ g : ℝ,let u:=s+q
          let z:=g-j.speed*(u-j.epoch)
          |z-c|≤M*(V*T₀) →
          (z∈Icc (j.u+4*A*V) (j.v-4*A*V) ∨ (u∈Icc p.start p.finish ∧ |g-p.center u|≤3*p.width)) →
          ¬receiverWeakFlankPoint φ hφ cW δW V u g →
          ∃ i∈I,i%(m:ℤ)=0 ∧ |Y i q-z|≤h*V ∧ m≤(I.filter (fun k=>Y k q=Y i q)).card ∧
            receiverStrongFeet H T₀ S j.u j.v h (2*h*A₀) q (Y i q) ∧
            (∀ k∈I,k%(m:ℤ)=0 → Y k q=Y i q ∨ 4*rad+2*h*V< |Y k q-Y i q|) ∧
            ∀ rp : 0<rad,V^(1-(1/1000000:ℝ))/16≤physicalTwoFlankHalfJump φ hφ rad rp u (Y i q+j.speed*(u-j.epoch)) := by
  classical
  obtain ⟨N,Np,unite⟩:=separated_scale_receiver_wide_union M Mp
  filter_upwards [separated_scale_receiver_weak_patch wc wg wr wδ ((N:ℝ)*F) ζ (mul_nonneg (Nat.cast_nonneg _) Fp) saving,
    eventually_ge_atTop (1:ℝ)] with V pay V1
  intro r h T₀ S rad step A₀ μ
  obtain ⟨m,mp,ml,mh,patch⟩:=pay
  refine ⟨m,mp,ml,mh,?_⟩
  intro φ hφ d α d1 p t ht x hx o j A L R s H I
  obtain ⟨Y,grid,use⟩:=patch d1 p t ht x hx o
  refine ⟨Y,grid,?_⟩
  intro c
  let e:=ζ+(3/10000000000+2/10000000000:ℝ)
  let good:=fun (q z:ℝ)=>∀ g:ℝ,q∈Icc T₀ S → g-j.speed*(s+q-j.epoch)=z →
    (z∈Icc (j.u+4*A*V) (j.v-4*A*V) ∨ (s+q∈Icc p.start p.finish ∧ |g-p.center (s+q)|≤3*p.width)) →
    ¬receiverWeakFlankPoint φ hφ cW δW V (s+q) g →
    ∃ i∈I,i%(m:ℤ)=0 ∧ |Y i q-z|≤h*V ∧ m≤(I.filter (fun k=>Y k q=Y i q)).card ∧
      receiverStrongFeet H T₀ S j.u j.v h (2*h*A₀) q (Y i q) ∧
      (∀ k∈I,k%(m:ℤ)=0 → Y k q=Y i q ∨ 4*rad+2*h*V< |Y k q-Y i q|) ∧
      ∀ rp : 0<rad,V^(1-(1/1000000:ℝ))/16≤physicalTwoFlankHalfJump φ hφ rad rp (s+q) (Y i q+j.speed*(s+q-j.epoch))
  have vp:=zero_lt_one.trans_le V1
  have tp : 0<T₀:=by dsimp only [T₀,h,r];positivity
  obtain ⟨B,bm,bc,out⟩:=unite (a:=T₀) (b:=S) (c:=c) (F:=F*V^e) (T:=T₀) (mul_pos vp tp)
    (mul_nonneg Fp (Real.rpow_nonneg vp.le _)) good (by
      intro y
      obtain ⟨B,bm,bc,out⟩:=use y
      refine ⟨B,bm,?_,?_⟩
      · change (((N:ℝ)*F)*V^e)*μ.real B≤T₀ at bc
        rwa [←mul_assoc (N:ℝ) F (V^e)]
      intro q qb z zy g hq gz sp hot
      subst z
      obtain ⟨i,ij,coarse,near,fib,feet,iso,amp⟩:=out q hq qb g zy sp hot
      refine ⟨i,Finset.inter_subset_left ij,coarse,near,fib.trans (Finset.card_le_card ?_),feet,iso,amp⟩
      intro k hk
      obtain ⟨kj,eq⟩:=Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.inter_subset_left kj,eq⟩)
  refine ⟨B,bm,bc,?_⟩
  intro q hq qb g u z zc sp hot
  exact out q qb z zc g hq rfl sp hot

end KS.Stability
