import KS.Stability.DeepWings.ActualPhysicalDeepMacroManyLabels
import KS.Stability.DeepWings.ActualPhysicalCoarseMacroStrongSample
import KS.Stability.DeepWings.ActualCoarseStrideChoice
import KS.Stability.DeepWings.ActualFineGridRange
import KS.Stability.DeepWings.ActualPhysicalMarkerOrder
import KS.Stability.DeepWings.ActualStridePacket

open Set Filter MeasureTheory SchwartzMap

namespace KS.Stability

set_option maxHeartbeats 1000000 in
/-- A short-age deep point is either near a distinct mark of the fixed
coarse lattice, or yields a strong measured physical two-flank sample
on that same lattice. The lattice is selected before the background,
the observation time, and the receiving point. -/
theorem actual_deep_wing_short_deep_coarse_sample {κg θ j : ℝ} (kg : 0<κg)
    (kg1 : κg≤1) (hj : (211/200:ℝ)*κg<j) (θ0 : 0≤θ) (θsmall : θ<κg/12000) :
    ∀ᶠ V : ℝ in atTop,
    let r := V^(-(1/3:ℝ))
    let h := r^4*V^j
    let T₀ := h*V^(κg/3000)
    let rad := h*V*V^(κg/6000)
    let step := T₀*V^(1-κg/6000)
    ∃ m : ℕ,0<m ∧ V^(κg/12000)/2≤(m:ℝ) ∧ (m:ℝ)≤V^(κg/12000) ∧
    ∀ T∈Icc T₀ (2*T₀),
    ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (p epoch s a b L R o x : ℝ),
    0<s-h-4*r^4 → L≤R →
    a+(5*h+T)*V<L-V*T → R+V*T<b-(5*h+T)*V →
    L≤x-4*rad-3*h*V-V*T → x+4*rad+3*h*V+V*T≤R →
    (∀ t∈Icc (s-h-4*r^4) (s+T),∀ z∈Icc (a-8*r) (b+8*r),
      |physicalKSGalileanVelocity φ hφ p epoch t z|≤V) →
    let H := fun t => physicalKSGalileanHeight φ hφ p epoch (s+t)
    h*V^(2-θ)≤H T x-twoFootEnvelopeIn (H T) h a b x →
    ∀ Y : ℤ→ℝ→ℝ,
    (∀ i : ℤ,o+i*step∈Icc L R → Y i 0=o+i*step ∧ AbsolutelyContinuousOnInterval (Y i) 0 T ∧
      (∀ t∈Icc 0 T,∀ u∈Icc 0 T, |Y i t-Y i u|≤V*|t-u|) ∧ actualFiniteMarkerVelocity H a b h T (Y i)) →
    let I := Finset.Icc ⌈(L-o)/step⌉ ⌊(R-o)/step⌋
    ∃ i∈I,i%(m:ℤ)=0 ∧ |Y i T-x|≤h*V ∧ m≤(I.filter (fun k=>Y k T=Y i T)).card ∧
      (∃ l∈Icc a b,∃ f∈Icc a b, h*V^(2-θ)/(4*V)<f-l ∧
        (∀ y∈Icc a b,shallowForesightAction (H T) h (Y i T) l≤shallowForesightAction (H T) h (Y i T) y) ∧
        ∀ y∈Icc a b,shallowForesightAction (H T) h (Y i T) f≤shallowForesightAction (H T) h (Y i T) y) ∧
      ((∃ k∈I,k%(m:ℤ)=0 ∧ 0 < |Y k T-Y i T| ∧ |Y k T-Y i T|≤4*rad+2*h*V) ∨
        ∀ rp : 0<rad,V^(1-θ)/16≤physicalTwoFlankHalfJump φ hφ rad rp (s+T) (Y i T+p*(s+T-epoch))) := by
  classical
  have gp : 0<κg/6000 := by positivity
  have upper : θ<(κg/6000)/2 := by linarith
  have exp : 0<κg/6000-θ := by linarith
  filter_upwards [actual_deep_wing_physical_deep_macro_many_labels kg kg1 hj θ0 θsmall,
    actual_deep_wing_physical_coarse_macro_strong_sample kg kg1 hj θsmall,
    actual_deep_wing_coarse_stride_choice gp upper,
    (tendsto_rpow_atTop exp).eventually (eventually_ge_atTop (64:ℝ)),
    eventually_ge_atTop (1:ℝ)] with V capture sample stride large V1
  intro r h T₀ rad step
  obtain ⟨m,mp,ml,mh,mt⟩ := stride
  rw [show κg/6000/2=κg/12000 by ring] at ml mh
  refine ⟨m,mp,ml,mh,?_⟩
  intro T hT φ hφ p epoch s a b L R o x past LR low high left right cap H deep Y marks I
  have Vp := zero_lt_one.trans_le V1
  have hp : 0<h := mul_pos (pow_pos (Real.rpow_pos_of_pos Vp _) _) (Real.rpow_pos_of_pos Vp _)
  have Tp : 0<T := (mul_pos hp (Real.rpow_pos_of_pos Vp _)).trans_le hT.1
  have radp : 0<rad := by dsimp only [rad]; positivity
  have stepp : 0<step := by dsimp only [step,T₀]; positivity
  have grid := (actual_deep_wing_fine_grid_range (o:=o) stepp LR).1
  have left₀ : L≤x-2*h*V-V*T := by linarith only [left,radp.le,mul_nonneg hp.le Vp.le]
  have right₀ : x+2*h*V+V*T≤R := by linarith only [right,radp.le,mul_nonneg hp.le Vp.le]
  obtain ⟨i,hi,close,feet,many⟩ := capture large T hT φ hφ p epoch s a b L R o x
    past low high left₀ right₀ cap deep I Y (fun k hk=>(grid k).mpr hk) marks
  let F := I.filter (fun k=>Y k T=Y i T)
  have size : m≤F.card := by exact_mod_cast mt.trans many
  have h0 : 0<s := by linarith only [past,hp.le,pow_nonneg (Real.rpow_nonneg Vp.le (-(1/3:ℝ))) 4]
  have hc : ∀ t∈Icc 0 T,ContinuousOn (H t) (Icc a b) := by
    intro t ht
    exact (continuous_iff_continuousAt.mpr (fun z=>
      (hasDerivAt_physicalKSGalileanHeight_space φ hφ p epoch (s+t) z
        (by linarith only [h0,ht.1])).continuousAt)).continuousOn
  have ordered : MonotoneOn (fun i=>Y i T) (I:Set ℤ) := by
    intro i hi j hj ij
    have ei := marks i ((grid i).mp hi)
    have ej := marks j ((grid j).mp hj)
    apply actual_deep_wing_physical_marker_order H hp le_rfl Tp.le le_rfl hc
      (Y i) (Y j) ei.2.1 ej.2.1 ei.2.2.2 ej.2.2.2
    rw [ei.1,ej.1]
    have ij' : (i:ℝ)≤(j:ℝ) := by exact_mod_cast ij
    linarith only [mul_le_mul_of_nonneg_right ij' stepp.le]
  have packet (k : ℤ) (hk : k∈F) (l : ℤ) (hl : l∈F) (u : ℤ) (ku : k≤u) (ul : u≤l) : u∈F := by
    obtain ⟨ki,ke⟩ := Finset.mem_filter.mp hk
    obtain ⟨li,leq⟩ := Finset.mem_filter.mp hl
    have ui : u∈I := Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp ki).1.trans ku,ul.trans (Finset.mem_Icc.mp li).2⟩
    exact Finset.mem_filter.mpr ⟨ui,le_antisymm ((ordered ui li ul).trans_eq leq) (ke.symm.trans_le (ordered ki ui ku))⟩
  obtain ⟨k,hk,modulus⟩ := actual_deep_wing_stride_hits_packet mp F packet size
  obtain ⟨ki,coincide⟩ := Finset.mem_filter.mp hk
  have marked : o+(k:ℝ)*step∈Icc L R := (grid k).mp ki
  have closek : |Y k T-x|≤h*V := by rwa [coincide]
  have fib : m≤(I.filter (fun z=>Y z T=Y k T)).card := by simpa only [coincide] using size
  obtain ⟨l,hl,f,hf,lr,rf,lo,fo⟩ := feet
  have spread : 2*(h*V^(2-θ)/(8*V))<f-l := by linarith only [lr,rf]
  refine ⟨k,ki,modulus,closek,fib,⟨l,hl,f,hf,?_,?_,?_⟩,?_⟩
  · convert spread using 1
    field_simp
    ring
  · simpa only [coincide] using lo
  · simpa only [coincide] using fo
  by_cases near : ∃ l∈I,l%(m:ℤ)=0 ∧ 0 < |Y l T-Y k T| ∧ |Y l T-Y k T|≤4*rad+2*h*V
  · exact Or.inl near
  right
  have iso (l : ℤ) (hl : o+(l:ℝ)*step∈Icc L R) (lm : l%(m:ℤ)=0) :
      Y l T=Y k T ∨ 4*rad+2*h*V < |Y l T-Y k T| := by
    by_cases same : Y l T=Y k T
    · exact Or.inl same
    exact Or.inr (lt_of_not_ge (fun q=>near ⟨l,(grid l).mpr hl,lm,abs_pos.mpr (sub_ne_zero.mpr same),q⟩))
  have kl : L≤Y k T-4*rad-2*h*V-V*T := by linarith only [left, (abs_le.mp closek).1]
  have kr : Y k T+4*rad+2*h*V+V*T≤R := by linarith only [right, (abs_le.mp closek).2]
  let shift := p*(s+T-epoch)
  let G := fun z=>physicalKSHeight φ hφ (s+T) z-p*z
  have translate (z : ℝ) :
      G (z+shift)=H T z-(p*shift-p^2*(s+T-epoch)/2) := by
    dsimp only [G,H,shift,physicalKSGalileanHeight]
    ring
  have act (z : ℝ) :
      shallowForesightAction G h (Y k T+shift) (z+shift)=
      shallowForesightAction (H T) h (Y i T) z-(p*shift-p^2*(s+T-epoch)/2) := by
    unfold shallowForesightAction
    rw [translate,coincide,add_sub_add_right_eq_sub]
    ring
  have transfer (z : ℝ) (Hmin : ∀ d∈Icc a b,shallowForesightAction (H T) h (Y i T) z≤shallowForesightAction (H T) h (Y i T) d) :
      ∀ d∈Icc (a+shift) (b+shift),shallowForesightAction G h (Y k T+shift) (z+shift)≤shallowForesightAction G h (Y k T+shift) d := by
    intro d dh
    have I : d-shift∈Icc a b := ⟨by linarith only [dh.1],by linarith only [dh.2]⟩
    calc
      _ ≤ shallowForesightAction G h (Y k T+shift) ((d-shift)+shift) := by
        rw [act,act]
        exact sub_le_sub_right (Hmin _ I) _
      _ = _ := by
        rw [sub_add_cancel]
  have jump : V^(1-θ)/8≤((Y k T+shift-(l+shift))/h-(Y k T+shift-(f+shift))/h)/2 := by
    rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,←sub_div,sub_sub_sub_cancel_left]
    show V^(1-θ)/8≤(f-l)/h/2
    have power : V^(2-θ)=V^(1-θ)*V := by
      calc
        V^(2-θ)=V^(1-θ+1) := by congr 1; ring
        _=V^(1-θ)*V := by rw [Real.rpow_add Vp,Real.rpow_one]
    rw [power,show h*(V^(1-θ)*V)/(8*V)=h*V^(1-θ)/8 by field_simp] at spread
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    apply (le_div_iff₀ hp).mpr
    linarith only [spread]
  exact sample m mp mh T hT φ hφ p epoch s a b L R o past LR low high cap Y marks k marked modulus
    kl kr iso _ ⟨by linarith only [hl.1],by linarith only [hl.2]⟩
    _ ⟨by linarith only [hf.1],by linarith only [hf.2]⟩ (transfer l lo) (transfer f fo) jump

end KS.Stability
