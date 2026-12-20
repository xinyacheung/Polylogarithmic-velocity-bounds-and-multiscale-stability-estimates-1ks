import KS.Stability.FiniteIntervals.HLActualStoppedProtection
import KS.Stability.Reverse.C1StoppedWindowBalance
import KS.Stability.FiniteIntervals.HLReversePrefixTrace
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Complete physical deep-cell energy with its fourth-order bending,
ancestral gradient, excess geometry and depth gap retained for the
matched localized spectral test. The majorant may have either sign. -/
theorem finite_HL_actual_deep_prefix_form {κ D α c₁ σ : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤D) (budget : 4+κ<D*(κ/2000)) (ha : 0<α) (hsplit : 2*κ<α)
    (hE : 0<4/3-α-2*κ) (h₁ : α+2*κ<4*c₁/3) (h₃ : α+2*κ+8*c₁<27*σ) :
    ∃ E₀ m : ℝ,0≤E₀ ∧ 1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {T : ℝ≥0}
    {M : ℝ} {f : CellL2} (V₀ : ℝ) (n : ℕ),let A:=scaleAmplitude V₀ (κ/2000)
    ∀ (p : (i : Fin (n+1)) → HLProtectedReceiver φ hφ (A i.val) D α)
    (s left width v e : ℝ)
    (W : ReverseClampedEvolution φ hφ s (affineWall T left v) (affineWall T width e) v e M f),
    let j:=fun i=>(p i).layer
    let time:=fun r : ℝ=>s+T.val-r
    let X₀:=fun r : ℝ=>left+v*(T.val-r)
    let w:=fun r : ℝ=>width+e*(T.val-r)
    let q:=actualAncestorReverseWeight j s T.val left width v e
    let P:=fun r=>W.agePath (projIcc 0 T.val T.property r)
    let Y:=fun r x=>Real.exp (∑ i,(j i).observe 0 0 x (time r))*((Real.sqrt (w r))⁻¹*jetRep (W.ageCurvature r) ((x-X₀ r)/(w r)))
    let energy:=fun r=>roughCellPair (fun y=>q (r,y)) (P r) (P r)
    let comp:=fun r=>(∫ x,deriv (physicalKSHeightSlope φ hφ (time r)) x*(Y r x)^2)/2
    let V:=A n
    let Δ:=fun r x=>∑ i,(j i).θ*(deriv ((j i).bareObservation 0 0 (time r)) x)^2
    let G:=fun r x=>∑ i,(j i).θ/2*((j i).observedGeometry 0 0 (time r) x)
    let G₀:=fun r x=>(j (Fin.last n)).θ/2*((j (Fin.last n)).observedGeometry 0 0 (time r) x)
    let net:=fun r=>comp r-(1/4:ℝ)*(∫ x,(deriv (deriv (Y r)) x)^2)-(∫ x,Δ r x*(Y r x)^2)/8-
      ((∫ x,G r x*(Y r x)^2)-(∫ x,G₀ r x*(Y r x)^2))+
      (4-V^(4/3-α-2*κ)/256+E₀*V^(-2/3-α))*energy r
    1≤V₀ → m≤A n → 0<s → (∀ r∈Icc (0:ℝ) T.val,0<width+e*r) → |v| * T.val≤1 → |v+e| * T.val≤1 →
    (∀ i,(p i).start≤s ∧ s+T.val≤(p i).finish) →
    (∀ i r,r∈Icc (0:ℝ) T.val → ∀ x∈Icc (left+v*r) (left+v*r+(width+e*r)), |x-(p i).center (s+r)|≤3*(p i).width) →
    (∀ r∈Ioo (0:ℝ) T.val,∀ x∈Ioo (X₀ r) (X₀ r+w r),
      (j (Fin.last n)).age*(A n)^(2-κ)/2≤(j (Fin.last n)).bareObservation 0 0 (time r) x) →
    ∀ up : ℝ→ℝ,IntervalIntegrable up volume 0 T.val → (∀ᵐ r ∂volume.restrict (Ioo 0 T.val),net r≤up r) →
      ∀ b∈Icc (0:ℝ) T.val,energy b-energy 0≤2*∫ r in 0..b,up r := by
  obtain ⟨E0,ep,safe⟩:=finite_HL_actual_stopped_protection hk hk₁ D1 budget
  have g : 0<κ/2000 ∧ κ/2000<1 := ⟨by linarith,by linarith⟩
  obtain ⟨m,hm,compress⟩:=reverse_c1_stopped_window_balance ha g hsplit hE h₁ h₃
  refine ⟨E0,m,ep,hm,?_⟩
  intro φ hφ T M f V₀ n A p s left width v e W j time X₀ w q P Y energy comp V Δ G G₀ net V1 active sp wide leftSmall rightSmall times strip deep up hu over
  have amp (i : Fin (n+1)) : 1≤A i.val := Real.one_le_rpow V1 (pow_nonneg (by linarith only [g.2.le]) _)
  have last : (j (Fin.last n)).L.val=A n := (p _).amplitude
  have kcube : ((2*A n)^((3:ℝ)⁻¹))^(3:ℕ)=2*A n := Real.rpow_inv_natCast_pow (by have one:=(amp (Fin.last n));change 1≤A n at one;linarith) (by decide)
  obtain ⟨collars,domain,background⟩ := safe (fun i=>A i.val) p s T.val left width v e (j (Fin.last n)).speed _
    amp sp T.property wide leftSmall rightSmall times strip (by change |(j (Fin.last n)).speed-(j (Fin.last n)).speed|≤A n;rw [sub_self,abs_zero];exact zero_le_one.trans (amp (Fin.last n))) kcube
  intro endAge endRange
  have closed:=finite_HL_reverse_prefix_trace j s left width v e W sp (fun t=>wide t t.property)
    (fun r=>2*up r) (hu.const_mul 2)
  rw [←intervalIntegral.integral_const_mul]
  apply fun H=>closed H endAge endRange
  intro a h a0 ah hT
  have iah : Ioc a h ⊆ Ioo (0:ℝ) T.val := fun _ hr=>⟨a0.trans hr.1,hr.2.trans_lt hT⟩
  have sub : Icc a h ⊆ Icc (0:ℝ) T.val := fun _ hr=>⟨a0.le.trans hr.1,hr.2.trans hT.le⟩
  have int : IntervalIntegrable up volume a h := hu.mono_set (by simpa only [uIcc_of_le ah.le,uIcc_of_le T.property] using sub)
  have rr (x : ℝ) : time (s+T.val-x)=x := by dsimp only [time];ring
  have flip:=intervalIntegral.integral_comp_sub_left (a:=a) (b:=h) (fun z=>up (time z)) (s+T.val)
  simp only [rr] at flip
  rw [intervalIntegral.integral_const_mul,flip]
  obtain ⟨a₀,b₀,c₀,d₀,A',B,δ,pos,ord,times',geom,left',right',δpos,map⟩ := collars a h a0 ah hT
  have hd (t : TimeInterval T) : 0<affineWall T width e t := wide t t.property
  obtain ⟨b,c,hbc⟩:=reverse_lower_coefficients φ hφ s sp (affineWall T left v) (affineWall T width e) hd v e
  have bal:=compress n W sp hd b c hbc j (fun i=>(p i).protection) left width (fun _=>rfl) (fun _=>rfl)
    a₀ b₀ c₀ d₀ pos ord times' geom a h a0.le ah.le hT A' B δ left' right' δpos map
    (fun r hr=>domain r ⟨a0.trans hr.1,hr.2.trans_lt hT⟩) V₀ E0 ep V1 active
    (fun i=>by rw [show (j i).θ=(A i.val)^(-2/3-α) from (p i).weight];congr 1; ring)
    (fun i=>(p i).amplitude.le) (fun i=>by rw [show (j i).age=(A i.val)^D from (p i).age];exact Real.one_le_rpow (amp i) (zero_le_one.trans D1)) last
  apply (bal ?_).2 up int
  · exact ae_mono (Measure.restrict_mono_set (μ:=volume) iah) over
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=a) (b:=h))] with r hr
  have win : r∈Ioo (0:ℝ) T.val := ⟨a0.trans hr.1,hr.2.trans_lt hT⟩
  exact ⟨fun x hx=>(background r win x hx).1,deep r win,fun x hx=>(background r win x hx).2.2⟩
end KS.Stability
