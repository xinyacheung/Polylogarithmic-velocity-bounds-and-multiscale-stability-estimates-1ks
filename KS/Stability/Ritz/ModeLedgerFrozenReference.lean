import KS.Stability.Ritz.ModeLedgerFullWave
import KS.Stability.Ritz.ModeLedgerFrozenSlots
open Set MeasureTheory Metric
namespace KS.Stability.RitzModeLedger
open ShotIntegerCertificate

noncomputable def frozenWeight (Φ:ℝ→ℝ) (x:ℝ) := flankReferenceProfile (31/25) (5/4) (Φ x)
noncomputable def frozenBend (Φ:ℝ→ℝ) (x:ℝ) := -(2*iteratedDeriv 2 (frozenWeight Φ) x)
noncomputable def frozenPotential (Φ:ℝ→ℝ) (x:ℝ) :=
  (iteratedDeriv 4 (frozenWeight Φ) x+(0:ℝ)*iteratedDeriv 2 (frozenWeight Φ) x-deriv (frozenWeight Φ*Φ) x)/2

structure FrozenReference (Φ:ℝ→ℝ) (Ct:ℝ) : Prop where
  nonneg : 0≤Ct
  regular : ContDiff ℝ 6 Φ
  amplitude : ∀ x,|Φ x|≤31/25
  odd : ∀ x,Φ (-x)= -Φ x
  wave : ∀ x,iteratedDeriv 4 Φ x+Φ x*deriv Φ x=0
  far : ∀ x,0≤x → |Φ x+1|≤6*Real.exp (-(1/3:ℝ)*x) ∧ |Φ (-x)-1|≤6*Real.exp (-(1/3:ℝ)*x)
  jets : ∀ x,∀ j:ℕ,1≤j → j≤4 → |iteratedDeriv j Φ x|≤100*Real.exp (-(1/3:ℝ)*|x|)
  weight_eq : frozenWeight Φ=fun x=>1-(3/20:ℝ)*(Φ x)^4
  bend_eq : frozenBend Φ=fun x=>(3/10:ℝ)*iteratedDeriv 2 (fun y=>(Φ y)^4) x
  potential_eq : frozenPotential Φ=fun x=> -(3/40:ℝ)*iteratedDeriv 4 (fun y=>(Φ y)^4) x-
    (1/2:ℝ)*deriv Φ x+(3/40:ℝ)*deriv (fun y=>(Φ y)^5) x
  weight_continuous : Continuous (frozenWeight Φ)
  bend_continuous : Continuous (frozenBend Φ)
  potential_continuous : Continuous (frozenPotential Φ)
  tail : ∀ x,|frozenBend Φ x|≤Ct*Real.exp (-(1/3:ℝ)*|x|) ∧ |frozenPotential Φ x|≤Ct*Real.exp (-(1/3:ℝ)*|x|)
  integrals : ∀ (G:ℝ→ℝ),ContDiff ℝ 1 G → (∀ l u,AbsolutelyContinuousOnInterval (deriv G) l u) →
    Integrable (fun x=>(deriv (deriv G) x)^2) →
    Integrable (fun x=>frozenWeight Φ x*(deriv (deriv G) x)^2) ∧
    Integrable (fun x=>frozenBend Φ x*(deriv G x)^2) ∧ Integrable (fun x=>frozenPotential Φ x*(G x)^2)
  margin : ∀ (G:ℝ→ℝ),ContDiff ℝ 1 G → (∀ l u,AbsolutelyContinuousOnInterval (deriv G) l u) →
    Integrable (fun x=>(deriv (deriv G) x)^2) →
    (1/1200000:ℝ)*((G 0)^2+(deriv G 0)^2+(∫ x,(deriv (deriv G) x)^2))≤
      ∫ x,frozenWeight Φ x*(deriv (deriv G) x)^2+frozenBend Φ x*(deriv G x)^2+frozenPotential Φ x*(G x)^2

theorem frozen_reference_at_root :
    ∃ r : ℝ,99/100≤r ∧ r≤1 ∧ r^3+0*r=1 ∧
    let z:ℂ:=⟨r/2,Real.sqrt (3*r^2+4*(0:ℝ))/2⟩
    ∃ p∈closedBall centerP (1/10^10:ℝ),
    let Φ:=shockExtend (-1) (fun x=> -1+(∑' n,shockSpatialLayer 0 z (shotArg p) 0 n x).re)
    shotFull 0 z 0 p=1 ∧ shotFull 0 z 2 p=0 ∧ ∃ Ct:ℝ,FrozenReference Φ Ct := by
  obtain ⟨r,rl,ru,rt,p,hp,h0,h2,_,_,prof,far,spec⟩:=shooting_full_line_free_margin (ε:=0) (by norm_num) (by norm_num)
  refine ⟨r,rl,ru,rt,?_⟩;intro z;refine ⟨p,hp,?_⟩;intro Φ
  refine ⟨h0,h2,?_⟩
  have cap:=physical_shooting_range (ε:=0) (by norm_num) (by norm_num) rl ru rt hp h0 h2
  obtain ⟨cf,wave,jets⟩:=fixed_jet_envelope rl ru rt hp h0 h2
  let W:=fun x=>1-(3/20:ℝ)*(Φ x)^4
  let B:=fun x=>(3/10:ℝ)*iteratedDeriv 2 (fun y=>(Φ y)^4) x
  let A:=fun x=> -(3/40:ℝ)*iteratedDeriv 4 (fun y=>(Φ y)^4) x-(1/2:ℝ)*deriv Φ x+
    (3/40:ℝ)*deriv (fun y=>(Φ y)^5) x-((0:ℝ)/4)*B x
  obtain ⟨eqW,eqB,eqA⟩:=frozen_slots Φ cf cap wave
  change frozenWeight Φ=W at eqW
  change frozenBend Φ=B at eqB
  change frozenPotential Φ=A at eqA
  obtain ⟨Ct,cp,dec⟩:=frozen_slot_decay Φ cf cap jets
  obtain ⟨_,_,ca,cb,iv,ij⟩:=qualified_moments (ε:=0) (by norm_num) (by norm_num) rl ru rt hp h0 h2
  have odd(x:ℝ):Φ (-x)= -Φ x:=(prof x).1
  have sym:=physical_slots_even 0 Φ odd
  have wp:∀ x,|W x|≤362:=by
    intro x;have C:=pow_le_pow_left₀ (abs_nonneg _) (cap x) 4
    rw [←abs_pow,abs_of_nonneg (by positivity : 0≤(Φ x)^4)] at C
    dsimp only [W];apply abs_le.mpr
    constructor
    · linarith only [C]
    · exact (sub_le_self _ (mul_nonneg (by norm_num) (by positivity))).trans (by norm_num)
  have wc:Continuous W:=by dsimp only [W];fun_prop
  have mk (G:ℝ→ℝ) (dG:ContDiff ℝ 1 G) (ig:Integrable (fun x=>(deriv (deriv G) x)^2)) :
      (∀ a b,AbsolutelyContinuousOnInterval G a b) ∧ MemLp (deriv (deriv G)) 2 volume := by
    refine ⟨fun a b=>dG.contDiffOn.absolutelyContinuousOnInterval,?_⟩
    exact (memLp_two_iff_integrable_sq (measurable_deriv _).aestronglyMeasurable).mpr ig
  have I (G:ℝ→ℝ) (dG:ContDiff ℝ 1 G) (ad:∀ l u,AbsolutelyContinuousOnInterval (deriv G) l u)
      (ig:Integrable (fun x=>(deriv (deriv G) x)^2)) :=
    full_test_integrability W B A G wc.measurable cb.measurable ca.measurable wp (fun x=>(sym x).2.1)
      (fun x=>(sym x).2.2) ij iv (mk G dG ig).1 ad (mk G dG ig).2
  refine ⟨Ct,⟨cp,cf,cap,odd,wave,far,jets,eqW,eqB,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · simpa only [A,zero_div,zero_mul,sub_zero] using eqA
  · rw [eqW];exact wc
  · rw [eqB];exact cb
  · rw [eqA];exact ca
  · intro x;rw [eqA,eqB];exact dec x
  · intro G dg ad ig;rw [eqW,eqB,eqA];exact I G dg ad ig
  · intro G dg ad ig
    obtain ⟨wi,bi,ai⟩:=I G dg ad ig
    have wb : Integrable (fun x=>W x*(deriv (deriv G) x)^2+B x*(deriv G x)^2) := wi.add bi
    rw [eqW,eqB,eqA,integral_add wb ai,integral_add wi bi]
    exact spec G (mk G dg ig).1 ad (mk G dg ig).2

theorem frozen_reference : ∃ (Φ:ℝ→ℝ) (Ct:ℝ),FrozenReference Φ Ct := by
  obtain ⟨r,rl,ru,rt,p,hp,h0,h2,Ct,H⟩:=frozen_reference_at_root
  exact ⟨_,Ct,H⟩

end KS.Stability.RitzModeLedger
