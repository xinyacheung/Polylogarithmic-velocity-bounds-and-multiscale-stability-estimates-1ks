import KS.Stability.Flanks.LatticeMarker
open Set MeasureTheory Filter SchwartzMap
namespace KS.Stability
theorem macro_flank_weak_or_one_marker {cW δW : ℝ} (wc : cW≤1/1000000000) (wg : (3/10000000000+2/10000000000:ℝ)<4*cW/3) (wr : cW/3<δW) (wδ : δW≤1/3) (Γ F ζ : ℝ) (gp : 1≤Γ) (fp : 0≤F)
    (saving : ζ+(3/10000000000+2/10000000000:ℝ)<1/24000-1/1000000) :
    ∃ floor : ℝ,∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {amps : ℕ→ℝ} {n : ℕ} {d α : ℝ},
    1≤d → floor≤amps n → ∀ w : JointWallPhysicalReceiverWindow φ hφ amps n d α,
    let V:=amps n
    let h:=(V^(-(1/3:ℝ)))^4*V^(3/4:ℝ)
    let T:=h*V^((1/2:ℝ)/3000)
    let W:=4096*Γ*(V*T)
    let S:=2*T
    let s:=w.b-S
    let rad:=h*V*V^((1/2:ℝ)/6000)
    let step:=T*V^(1-(1/2:ℝ)/6000)
    let p:=w.history (Fin.last n)
    let j:=p.layer
    let H:=fun q=>physicalKSGalileanHeight φ hφ j.speed j.epoch (s+q)
    let I:=Finset.Icc ⌈(j.u+2*j.age*V)/step⌉ ⌊(j.v-2*j.age*V)/step⌋
    w.b-w.a=T → ∀ o : ℝ,(∀ u∈Icc w.a w.b,∀ g∈Icc (w.L u) (w.L u+w.D u),|g-(o+j.speed*u)|≤3*W) →
    ∃ (m : ℕ) (Y : ℤ→ℝ→ℝ) (bad : Set ℝ),0<m ∧ V^(1/24000:ℝ)/2≤(m:ℝ) ∧ (m:ℝ)≤V^(1/24000:ℝ) ∧
      (∀ i∈I,Y i 0=(i:ℝ)*step ∧ AbsolutelyContinuousOnInterval (Y i) 0 S ∧
        (∀ u∈Icc 0 S,∀ v∈Icc 0 S,|Y i u-Y i v|≤V*|u-v|) ∧ actualFiniteMarkerVelocity H j.u j.v h S (Y i)) ∧ MeasurableSet bad ∧
      F*V^(ζ+(3/10000000000+2/10000000000:ℝ))*((volume : Measure ℝ).restrict (Ioc w.a w.b)).real bad≤T ∧
      ∀ t∈Icc w.a w.b,t∉bad → ∀ v : ℤ,
        let R:=V^(-1/3+δW)
        let χ:=macroFlankLatticeHat R v
        let q:=t-s
        let drift:=j.speed*(t-j.epoch)
        let weak:=receiverWeakFlankPoint φ hφ cW δW V t
        (∀ x∈Icc (w.L t) (w.L t+w.D t),χ x≠0 → weak x) ∨
        ∃ i∈I,i%(m:ℤ)=0 ∧ m≤(I.filter (fun k=>Y k q=Y i q)).card ∧
          receiverStrongFeet H T S j.u j.v h (2*h*(V^(1-1/1000000:ℝ)/8)) q (Y i q) ∧
          (∀ rp : 0<rad,V^(1-(1/1000000:ℝ))/16≤physicalTwoFlankHalfJump φ hφ rad rp t (Y i q+drift)) ∧
          (∀ k∈I,k%(m:ℤ)=0 → Y k q=Y i q ∨ 4*rad+2*h*V< |Y k q-Y i q|) ∧
          (∀ x∈Icc (w.L t) (w.L t+w.D t),χ x≠0 → |Y i q-(x-drift)|≤h*V+2*R) ∧
          (∀ x∈Icc (w.L t) (w.L t+w.D t),χ x≠0 → ¬weak x → |Y i q-(x-drift)|≤h*V) := by
  obtain ⟨floor,wall⟩:=separated_scale_receiver_weak_wall_paths wc wg wr wδ Γ F ζ gp fp saving
  refine ⟨max 1 floor,?_⟩
  intro φ hφ amps n d α d1 high w V h T W S s rad step p j H I dur o strip
  have V1 : 1≤V:=(le_max_left ..).trans high
  have vp:=zero_lt_one.trans_le V1
  obtain ⟨m,Y,bad,mp,ml,mh,vel,bm,fee,hot⟩:=wall d1 ((le_max_right ..).trans high) w dur o strip
  refine ⟨m,Y,bad,mp,ml,mh,vel,bm,fee,?_⟩
  intro t ht hb v R χ q drift weak
  have rp : 0<R:=Real.rpow_pos_of_pos vp _
  have small : R≤1:=Real.rpow_le_one_of_one_le_of_nonpos V1 (by linarith only [wδ])
  have width : h*V=V^(5/12:ℝ):=by
    dsimp only [h]
    rw [←Real.rpow_natCast _ 4,←Real.rpow_mul vp.le,←Real.rpow_add vp]
    conv_lhs => rhs;rw [←Real.rpow_one V]
    rw [←Real.rpow_add vp];norm_num
  have big : 1≤h*V:=width ▸ Real.one_le_rpow V1 (by norm_num)
  have span : R≤rad:=small.trans (one_le_mul_of_one_le_of_one_le big (Real.one_le_rpow V1 (by norm_num)))
  let strong:=fun (i : ℤ)=>m≤(I.filter (fun k=>Y k q=Y i q)).card ∧
    receiverStrongFeet H T S j.u j.v h (2*h*(V^(1-1/1000000:ℝ)/8)) q (Y i q) ∧
    (∀ p : 0<rad,V^(1-(1/1000000:ℝ))/16≤physicalTwoFlankHalfJump φ hφ rad p t (Y i q+drift))
  have D:=macro_flank_lattice_marker (l:=w.L t) (r:=w.L t+w.D t) (drift:=drift) (err:=h*V)
    rp span I m (fun i=>Y i q) strong weak (by
      intro x hx nw
      obtain ⟨i,im,md,close,card,feet,iso,jump⟩:=hot t ht hb x hx nw
      change ∀ k∈I,k%(m:ℤ)=0 → Y k q=Y i q ∨ 4*rad+2*h*V< |Y k q-Y i q| at iso
      exact ⟨i,im,md,close,⟨card,feet,jump⟩,by simpa only [mul_assoc (2:ℝ) h V] using iso⟩) v
  rcases D with good|⟨i,im,md,⟨card,feet,jump⟩,iso,all,exc⟩
  · exact Or.inl good
  · exact Or.inr ⟨i,im,md,card,feet,jump,(by simpa only [mul_assoc (2:ℝ) h V] using iso),all,exc⟩

end KS.Stability

