import KS.Stability.SeparatedScales.ReceiverWeakCoarse
import KS.Stability.SeparatedScales.ReceiverPaidCover
import KS.Stability.SeparatedScales.ReceiverOutsidePatch
open Set MeasureTheory Filter SchwartzMap
namespace KS.Stability

/-- On one genuine stopped receiver choose the grid once before all
patches and all times. Each patch has a measured exceptional time set.
At all its other high-positive-pressure points one surviving true coarse
mark has both the measured physical amplitude and isolation. -/
theorem separated_scale_receiver_weak_patch {cW δW : ℝ} (wc : cW≤1/1000000000) (wg : (3/10000000000+2/10000000000:ℝ)<4*cW/3) (wr : cW/3<δW) (wδ : δW≤1/3) (F ζ : ℝ) (Fp : 0≤F) (saving : ζ+(3/10000000000+2/10000000000:ℝ)<1/24000-1/1000000) :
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
        ∀ c : ℝ,let J:=I ∩ Finset.Icc ⌈((c-10*V*T₀)-o)/step⌉ ⌊((c+10*V*T₀)-o)/step⌋
        ∃ cover : Set ℝ,MeasurableSet cover ∧ F*V^(ζ+(3/10000000000+2/10000000000:ℝ))*μ.real cover≤T₀ ∧
        ∀ q∈Icc T₀ S,q∉cover → ∀ g : ℝ,let u:=s+q
          let z:=g-j.speed*(u-j.epoch)
          |z-c|≤V*T₀ →
          (z∈Icc (j.u+4*A*V) (j.v-4*A*V) ∨ (u∈Icc p.start p.finish ∧ |g-p.center u|≤3*p.width)) →
          ¬receiverWeakFlankPoint φ hφ cW δW V u g →
          ∃ i∈J,i%(m:ℤ)=0 ∧ |Y i q-z|≤h*V ∧ m≤(J.filter (fun k=>Y k q=Y i q)).card ∧
            receiverStrongFeet H T₀ S j.u j.v h (2*h*A₀) q (Y i q) ∧
            (∀ k∈I,k%(m:ℤ)=0 → Y k q=Y i q ∨ 4*rad+2*h*V< |Y k q-Y i q|) ∧
            ∀ rp : 0<rad,V^(1-(1/1000000:ℝ))/16≤physicalTwoFlankHalfJump φ hφ rad rp u (Y i q+j.speed*(u-j.epoch)) := by
  classical
  obtain ⟨B,hB,field⟩:=separated_scale_receiver_edge_fields
  have Bp:=zero_lt_one.trans_le hB
  filter_upwards [field,separated_scale_receiver_weak_coarse wc wg wr wδ,separated_scale_receiver_powers,
    separated_scale_receiver_paid_cover F ζ Fp saving B Bp] with V paid coarse pars clock
  intro r h T₀ S rad step A₀ μ
  obtain ⟨m,mp,ml,mh,_,choice⟩:=coarse
  refine ⟨m,mp,ml,mh,?_⟩
  intro φ hφ d α d1 p t ht x hx o j A L R s H I
  obtain ⟨Y,grid,use⟩:=choice d1 p t ht x hx o
  refine ⟨Y,grid,?_⟩
  intro c J
  obtain ⟨V1,hp,_,Tp,_,bp,_,_⟩:=pars
  change 0<h at hp
  change 0<T₀ at Tp
  have vp:=zero_lt_one.trans_le V1
  have Sp : 0<S:=mul_pos (by norm_num) Tp
  let lo:=max ⌈(L-o)/step⌉ ⌈(c-10*V*T₀-o)/step⌉
  let hi:=min ⌊(R-o)/step⌋ ⌊(c+10*V*T₀-o)/step⌋
  have Jid : J=Finset.Icc lo hi := by
    ext k
    simp only [J,I,lo,hi,Finset.mem_inter,Finset.mem_Icc,max_le_iff,le_min_iff]
    tauto
  have A1 : 1≤A:=by change 1≤p.layer.age;rw [p.age];exact Real.one_le_rpow V1 (zero_le_one.trans d1)
  have av:=mul_nonneg (zero_le_one.trans A1) vp.le
  have room:=(p.room t ht x hx).2.2.2.1
  change x-j.speed*(t-j.epoch)∈Ioo (j.u+8*A*V) (j.v-8*A*V) at room
  have LR : L≤R:=by dsimp only [L,R];linarith only [room.1,room.2,av]
  have sp : 0<step:=mul_pos Tp (Real.rpow_pos_of_pos vp _)
  have mem:=(actual_deep_wing_fine_grid_range (o:=o) sp LR).1
  have rawgrid (i : ℤ) (ii : i∈Finset.Icc lo hi) :
      o+(i:ℝ)*step∈Icc L R ∧ Y i 0=o+(i:ℝ)*step ∧
      (∀ u∈Icc 0 S,∀ v∈Icc 0 S,|Y i u-Y i v|≤V*|u-v|) ∧ actualFiniteMarkerVelocity H j.u j.v h S (Y i) := by
    rw [←Jid] at ii
    have old : i∈I:=Finset.inter_subset_left ii
    have ii':=(mem i).mp old
    have row:=grid i ii'
    exact ⟨ii',row.1,row.2.2.1,row.2.2.2⟩
  have patch (q : ℝ) (hq : q∈Icc T₀ S):=separated_scale_receiver_patch_card (T:=q) (c:=c) (o:=o)
    V1 hp LR hq Y (fun k hk=>⟨(grid k hk).1,(grid k hk).2.2.1⟩)
  have card : (J.card:ℝ)≤21*V^(1/12000:ℝ) := (patch T₀ ⟨le_rfl,by dsimp only [S];linarith only [Tp]⟩).1
  rw [Jid] at card
  have ex₁ : (1/2:ℝ)/3000=1/6000:=by norm_num
  have ex₂ : (1/2:ℝ)/6000=1/12000:=by norm_num
  simp only [←ex₁,←ex₂] at clock
  rw [←ex₂] at card
  have costs:=clock h hp (paid d1 p t ht x hx) o lo hi m mp ml mh card Y
  obtain ⟨cover,cm,catchBad,cost⟩:=costs rawgrid
  refine ⟨cover,cm,?_,?_⟩
  · exact cost
  intro q hq clean g u z zc spatial hot
  have qpos:=Tp.trans_le hq.1
  have phys : u∈Icc (t-T₀) t:=by dsimp only [u,s,S];change q∈Icc T₀ (2*T₀) at hq;constructor <;> linarith only [hq.1,hq.2]
  have eq : u-s=q:=by dsimp only [u];ring
  have result:=use u phys g spatial hot
  try dsimp only at result
  rw [eq] at result
  have pos : 0<rad:=by dsimp only [rad];positivity
  have gap : 4*rad+2*h*V<7*rad := by
    have one : 1≤V^((1/2:ℝ)/6000):=Real.one_le_rpow V1 (by norm_num)
    have zlo:=mul_le_mul_of_nonneg_left one (mul_nonneg hp.le vp.le)
    have b : h*V≤rad:=by simpa only [mul_one] using zlo
    linarith only [b,pos]
  have width : h*V^(2-1/1000000:ℝ)/(4*V)=2*h*A₀ := by
    rw [show (2-1/1000000:ℝ)=1-1/1000000+1 by ring,Real.rpow_add vp,Real.rpow_one];dsimp only [A₀];field_simp;ring
  rw [width] at result
  apply separated_scale_receiver_outside_patch H Y hq gap _ ((patch q hq).2 z zc) _ result
  rintro ⟨v,hv,fib,k,ki,kp,kn⟩
  apply clean
  apply catchBad
  rw [←Jid] at card
  refine ⟨?_,v,?_,?_,k,?_,kp,?_⟩
  · exact hq
  · exact hv
  · simpa only [←Jid] using fib
  · simpa only [←Jid] using ki
  · exact kn

end KS.Stability
