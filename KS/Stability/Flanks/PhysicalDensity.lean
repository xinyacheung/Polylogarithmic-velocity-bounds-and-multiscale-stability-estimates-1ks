import KS.Stability.Reverse.JointFlankConjugatedPhysicalTime
import KS.Stability.FiniteIntervals.HLActualStoppedProtection
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- The measured squared mass and its signed derivative in reverse age.
The derivative includes the material derivative of the real flank weight. -/
noncomputable def macroFlankCellForms {n : ℕ} {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s : ℝ} {M : ℝ} {f : CellL2} (j : Fin n→PhysicalFiniteHeightLayer φ hφ)
    (left width v e : ℝ)
    (W : ReverseClampedEvolution φ hφ s (affineWall T left v) (affineWall T width e) v e M f)
    (R : ℝ) (hR : 0<R) (K r : ℝ) : ℝ×ℝ :=
    let X := ancestorReverseChart s T.val left width v e
    let g := physicalTwoFlankWeight φ hφ R hR K (31/25) (5/4)
    let q := fun z => actualAncestorReverseWeight j s T.val left width v e z/g (X z).1 (X z).2
    let P := fun r => W.agePath (projIcc 0 T.val T.property r)
    let Z := fun r => W.ageCurvature r
    let time := fun r : ℝ => s+T.val-r
    let X₀ := fun r : ℝ => left+v*(T.val-r)
    let w := fun r : ℝ => width+e*(T.val-r)
    let A₀ := fun r x => deriv (fun ξ => ∑ i,(j i).observe 0 0 ξ (time r)) x+deriv (fun ξ => -(Real.log (g (time r) ξ))/2) x
    let Y := fun r x => Real.exp ((∑ i,(j i).observe 0 0 x (time r))+(-(Real.log (g (time r) x))/2))*
      ((Real.sqrt (w r))⁻¹*jetRep (Z r) ((x-X₀ r)/(w r)))
    let form := fun r => ∫ x, -(deriv (deriv (Y r)) x+(A₀ r x)^2*Y r x)^2+
      (2*(A₀ r x*deriv (Y r) x)+deriv (A₀ r) x*Y r x)^2+(deriv (Y r) x)^2-(A₀ r x*Y r x)^2
    let press := fun r => ∫ x,(physicalFiniteSignedWeakPressure j 0 0 (time r,x)+(deriv (fun τ => g τ x) (time r)+physicalKSHeightSlope φ hφ (time r) x*deriv (g (time r)) x)/(2*g (time r) x))*(Y r x)^2
    (roughCellPair (fun y=>q (r,y)) (P r) (P r),2*(form r+press r))

theorem macro_flank_physical_density {κ d α : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤d) (budget : 4+κ<d*(κ/2000)) {n : ℕ} {T : ℝ≥0} {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {s M : ℝ} {f : CellL2} {A : ℕ→ℝ} (p : (i : Fin (n+1))→HLProtectedReceiver φ hφ (A i.val) d α)
    (left width v e : ℝ)
    (W : ReverseClampedEvolution φ hφ s (affineWall T left v) (affineWall T width e) v e M f)
    (R : ℝ) (hR : 0<R) (K : ℝ) (kp : 0<K)
    (amp : ∀ i : Fin (n+1),1≤A i.val) (sp : 0<s) (wide : ∀ r∈Icc (0:ℝ) T.val,0<width+e*r)
    (leftSmall : |v| * T.val≤1) (rightSmall : |v+e| * T.val≤1)
    (times : ∀ i,(p i).start≤s ∧ s+T.val≤(p i).finish)
    (strip : ∀ i r,r∈Icc (0:ℝ) T.val → ∀ x∈Icc (left+v*r) (left+v*r+(width+e*r)),|x-(p i).center (s+r)|≤3*(p i).width)
    (a h : ℝ) (a0 : 0<a) (ah : a<h) (hT : h<T.val) :
    let j:=fun i=>(p i).layer
    let F:=macroFlankCellForms j left width v e W R hR K
    IntervalIntegrable (fun r=>(F r).2) volume a h ∧
      ∀ r∈Icc a h,(F r).1-(F a).1=∫ t in a..r,(F t).2 := by
  intro j F
  obtain ⟨_,_,safe⟩:=finite_HL_actual_stopped_protection hk hk₁ D1 budget
  have v1:=amp (Fin.last n)
  have kcube : ((2*A n)^((3:ℝ)⁻¹))^(3:ℕ)=2*A n := Real.rpow_inv_natCast_pow (by change 1≤A n at v1;linarith) (by decide)
  obtain ⟨collars,domain,_⟩:=safe (fun i=>A i.val) p s T.val left width v e (j (Fin.last n)).speed _
    amp sp T.property wide leftSmall rightSmall times strip (by change |(j (Fin.last n)).speed-(j (Fin.last n)).speed|≤A n;rw [sub_self,abs_zero];exact zero_le_one.trans v1) kcube
  obtain ⟨a₀,b₀,c₀,d₀,A',B,δ,pos,ord,times',geom,left',right',δpos,map⟩:=collars a h a0 ah hT
  have hd (t : TimeInterval T) : 0<affineWall T width e t:=wide t t.property
  obtain ⟨b,c,hbc⟩:=reverse_lower_coefficients φ hφ s sp (affineWall T left v) (affineWall T width e) hd v e
  let time:=fun r : ℝ=>s+T.val-r
  have rr (x : ℝ) : s+T.val-time x=x := by dsimp only [time];ring
  have result (r : ℝ) (hr : r∈Icc a h) :
      IntervalIntegrable (fun t=>(F (time t)).2) volume (time r) (time a) ∧
        (F r).1-(F a).1=∫ t in time r..time a,(F (time t)).2 := by
    exact reverse_joint_flank_conjugated_physical_time W sp hd b c hbc j (fun i=>(p i).protection) left width
      R hR kp (by norm_num : (0:ℝ)≤31/25) (by norm_num : (31/25:ℝ)<5/4) (by norm_num)
      (fun _=>rfl) (fun _=>rfl) a₀ b₀ c₀ d₀ pos ord (by
        have mid:=map (x:=(a,0)) ⟨⟨left'.le,ah.le.trans right'.le⟩,⟨by linarith,by linarith⟩⟩
        exact mid.2.1.le.trans mid.2.2.le) times' geom a r a0.le hr.1 (hr.2.trans_lt hT) A' B δ left'
      (hr.2.trans_lt right') δpos map (fun u hu=>domain u ⟨a0.trans hu.1,(hu.2.trans hr.2).trans_lt hT⟩)
  have ii:=((result h ⟨ah.le,le_rfl⟩).1.comp_sub_left (s+T.val)).symm
  have rt (x : ℝ) : time (s+T.val-x)=x:=by dsimp only [time];ring
  refine ⟨by simpa only [rr,rt] using ii,?_⟩
  intro r hr
  rw [(result r hr).2]
  have flip:=intervalIntegral.integral_comp_sub_left (a:=time r) (b:=time a) (fun x=>(F x).2) (s+T.val)
  simpa only [rr,time] using flip

end KS.Stability
