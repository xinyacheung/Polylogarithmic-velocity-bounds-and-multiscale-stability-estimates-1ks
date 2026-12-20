import KS.Stability.SeparatedScales.ReceiverStrongMacroRegistered
import KS.Stability.SeparatedScales.ReceiverShoulderJets
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

/-- Signed ancestral form on an actual deep cell, from an independently certified normalized front and physical local measurements. -/
theorem separated_scale_receiver_strong_macro_curvature_registered {decay Ct κ D α c d s Bfit : ℝ}
    (om : 0<decay) (ct : 0≤Ct) (hk : 0<κ) (hk1 : κ≤1) (D1 : 1≤D) (budget : 4+κ<D*(κ/2000))
    (ha : 0<α) (hκ : 2*κ<α) (hEx : 0<4/3-α-2*κ)
    (wg : α+2*κ<4*c/3) (fg : α+2*κ+4*c<d) (hc : 0≤c) (c1 : c≤1) (d1 : d≤1/3)
    (bp : 1≤Bfit) (sp : 0<s) (ss : s≤1/3) (gain : 7*c/3≤s)
    (loss : α+2*κ=3/10000000000+2/10000000000) :
    ∃ B Dg J : ℝ,∃ L : NNReal,0≤B ∧ 0≤Dg ∧ 1≤J ∧ ∀ μ : ℝ,0<μ →
    let low₀:=min (1-3*(5/4:ℝ)^4/20) (17/20)
    let ε:=min (μ/(16*(Dg+1))) (min μ low₀/112)
    let _η:=min μ low₀/32
    ∃ floor : ℝ,1≤floor ∧ 0<ε/8 ∧ ∀ (Φ : ℝ→ℝ) (εw H : ℝ),1≤H → ContDiff ℝ 6 Φ → |εw|≤Bfit →
    (∀ y,|Φ y|≤Bfit ∧ |iteratedDeriv 6 Φ y|≤Bfit) →
    (∀ y,∀ (i:ℕ),1 ≤ i → i ≤ 4 → |iteratedDeriv i Φ y|≤Bfit*Real.exp (-decay*|y|)) →
    let wₛ:=fun z=>flankReferenceProfile (31/25) (5/4) (Φ z)
    let bₛ:=fun z=> -(2*iteratedDeriv 2 wₛ z)
    let vₛ:=fun z=>(iteratedDeriv 4 wₛ z+εw*iteratedDeriv 2 wₛ z-deriv (wₛ*Φ) z)/2
    Continuous wₛ → Continuous bₛ → Continuous vₛ →
    (∀ x,H≤|x| → |bₛ x|≤Ct*Real.exp (-decay*|x|) ∧ |vₛ x|≤Ct*Real.exp (-decay*|x|)) →
    (∀ (G : ℝ → ℝ),ContDiff ℝ 1 G → (∀ l u,AbsolutelyContinuousOnInterval (deriv G) l u) →
      Integrable (fun x => (deriv (deriv G) x)^2) →
      μ*((G 0)^2+(deriv G 0)^2+(∫ x,(deriv (deriv G) x)^2))≤
        ∫ x,wₛ x*(deriv (deriv G) x)^2+bₛ x*(deriv G x)^2+vₛ x*(G x)^2) →
    ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    (V₀ : ℝ) (n : ℕ),let amps:=scaleAmplitude V₀ (κ/2000)
    let M:=amps n
    1≤V₀ → floor≤M → ∀ recv : (i : Fin (n+1))→HLProtectedReceiver φ hφ (amps i.val) D α,
    let j:=fun i=>(recv i).layer
    ∀ t base width : ℝ,0<width → (∀ i,t∈Icc (recv i).start (recv i).finish) →
    (∀ i x,x∈Icc base (base+width) → |x-(recv i).center t|≤3*(recv i).width) →
    ∀ l u ξ k δ ηfit mₛ : ℝ,0<k → 0≤δ → δ≤1 → 0≤ηfit → ηfit≤1/2 →
    let a₁:=ξ-H/k
    let a₂:=ξ+H/k
    l≤a₁ → a₂≤u → (∀ x∈Icc l u,|x-base|≤M^D*M) →
    let r:=M^(-1/3+d)
    ∀ hr : 0<r, let K:=M^(1-c)
    let r₀ : ℝ:=31/25
    let r₁ : ℝ:=5/4
    let w:=physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t
    ∀ {p dp z : CellL2} (jet : CellZeroTraceJet p dp z)
    (χ : ℝ→ℝ) (cχ : ContDiff ℝ 2 χ) (compact : HasCompactSupport χ)
    (edge : ∀ x,x=l ∨ x=u → (x≤base ∨ base+width≤x) ∨ (χ x=0 ∧ deriv χ x=0)),
    let bg := fun x => (∑ i,(j i).observe 0 0 x t) + (-(Real.log (physicalTwoFlankWeight φ hφ r hr K r₀ r₁ t x))/2)
    let column := fun x => Real.exp (bg x)*((Real.sqrt width)⁻¹*jetRep z ((x-base)/width))
    let Y := fun x => χ x*column x
    let U := physicalKSHeightSlope φ hφ t
    let wt := fun x => deriv (fun s => physicalTwoFlankWeight φ hφ r hr K r₀ r₁ s x) t
    let b := fun x => -(Real.log (w x))/2
    let a := deriv b
    let A := deriv (fun x => ∑ i,(j i).observe 0 0 x t)
    let σ := fun x => A x+a x
    let mat := fun x => (wt x+U x*deriv w x)/(2*w x)
    K≤k^3 → k^3≤M →
    let tol:=2*(δ+(2*(Bfit+1)+1)*ηfit)+|k⁻¹^2-εw|
    let es:=J*((M/K*r⁻¹)/k)
    tol≤1 → es≤1 → H^4*(δ+es)^2≤1 →
    B*Real.exp (-(decay/2)*H)≤μ/8 → 17*H^4*((L:ℝ)*tol+|εw|)≤μ/8 →
    let y:=fun x=>k*(x-ξ)
    (∀ x∈Icc a₁ a₂,|(U x-mₛ)/k^3-Φ (y x)|≤δ ∧ ∀ (i:ℕ),1 ≤ i → i ≤ 4 →
      |iteratedDeriv i U x/(k^3*k^i)-iteratedDeriv i Φ (y x)|≤δ) →
    (∀ x∈Icc a₁ a₂,iteratedDeriv 4 Φ (y x)+εw*iteratedDeriv 2 Φ (y x)+Φ (y x)*deriv Φ (y x)=0 ∧
      |(physicalTwoFlankCenter φ hφ r hr t x-mₛ)/k^3|≤ηfit ∧
      |physicalTwoFlankAmplitude φ hφ r hr K t x/k^3-1|≤ηfit) →
    let ℓ:=M^(-1/3+s)
    ∀ pre post : ℝ,l≥pre → u+ℓ≤post → ∀ ψ : ℝ→ℝ,ContDiff ℝ 2 ψ →
    (∀ x,x∈Icc l a₁ ∨ x∈Icc a₂ u → ∀ y∈Ioo x (x+ℓ),ψ y=1) →
    (∫ y in pre..post,(deriv (deriv (ψ*(U-(fun z=>mₛ+k^3*Φ (k*(z-ξ)))))) y)^2)≤(k^3)^3*M^(-30*s) →
    (s/decay)*Real.log M≤H →
    tsupport Y⊆Icc l u →
    (∀ x∈Icc l u,Y x≠0 → (j (Fin.last n)).age*M^(2-κ)/2≤(j (Fin.last n)).bareObservation 0 0 t x) →
    macroFlankForm σ (fun x=>physicalFiniteSignedWeakPressure j 0 0 (t,x)+mat x) Y+4*(ε/8)*(∫ x,(deriv (deriv Y) x)^2)≤
      -(M^(4/3-α-2*κ)/512)*(∫ x,(Y x)^2) := by
  obtain ⟨Cfit,cfp,supply⟩:=separated_scale_receiver_shoulder_jets hc sp gain Bfit bp
  obtain ⟨stop,sh⟩:=eventually_atTop.1 supply
  obtain ⟨B,Dg,J,L,b0,d0,j1,front⟩:=separated_scale_receiver_strong_macro_registered om ct hk hk1 D1 budget ha hκ hEx wg fg hc c1 d1 bp cfp loss
  refine ⟨B,Dg,J,L,b0,d0,j1,?_⟩
  intro μ np low₀ ε η
  obtain ⟨floor,f1,ep,macroReady⟩:=front μ np
  refine ⟨max floor stop,f1.trans (le_max_left ..),ep,?_⟩
  intro Φ εw H hh cΦ eb bounds tails ws bs vs cw cb cv tail gap φ hφ V₀ n amps M h0 high recv j t base width hw times near l u ξ k δ ηfit mₛ kp δp dsmall ηpos ηhalf a₁ a₂ la bu geom r hr K r₀ r₁ w p dp z jet χ cχ compact edge bg column Y U wt b a A σ mat kl ku tol es ok e1 sm tailSmall slotSmall y fit anchor ℓ pre post pl up ψ cψ flat curvature wing support deep
  have large:=(le_max_left ..).trans high
  have hm:=f1.trans large
  let last:=Fin.last n
  have baseI : base∈Icc base (base+width):=⟨le_rfl,by linarith only [hw]⟩
  have nearBase:=near last base baseI
  have w0 : 0≤(recv last).width:=by linarith only [nearBase,abs_nonneg (base-(recv last).center t)]
  have buffer : 1≤M^D*M:=one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hm (zero_le_one.trans D1)) hm
  have ℓ1 : ℓ≤1:=Real.rpow_le_one_of_one_le_of_nonpos hm (by linarith only [ss])
  have past (x : ℝ) (xx : x∈Icc l u) (z : ℝ) (dist : |z-x|≤ℓ) : ProtectedActualFootPast φ hφ (j last).speed t z M:=by
    apply (recv last).foot t (times last)
    change |z-(recv last).center t|≤4*(recv last).width+4*M^D*M
    linarith only [abs_sub_le z x ((recv last).center t),abs_sub_le x base ((recv last).center t),geom x xx,dist,nearBase,buffer,w0,ℓ1]
  have zpos : 0≤H/k:=div_nonneg (zero_le_one.trans hh) kp.le
  have ξI : ξ∈Icc a₁ a₂:=⟨by dsimp only [a₁];linarith only [zpos],by dsimp only [a₂];linarith only [zpos]⟩
  have full : Icc a₁ a₂⊆Icc l u:=Icc_subset_Icc la bu
  have center:=past ξ (full ξI) ξ (by rw [sub_self,abs_zero];exact Real.rpow_nonneg (zero_le_one.trans hm) _)
  have ht : 0<t:=center.2.1.trans_le (sub_le_self _ (by positivity))
  have raw : |(U ξ-mₛ)/k^3-Φ 0|≤1:=by simpa only [y,sub_self,mul_zero] using ((fit ξ ξI).1.trans dsmall)
  have coreBounds (x : ℝ) (_ : x∈Icc a₁ a₂) : |Φ (y x)|≤Bfit ∧ ∀ (i:ℕ),1 ≤ i → i ≤ 4 → |iteratedDeriv i Φ (y x)|≤Bfit*Real.exp (-(decay*|y x|)):=by simpa only [neg_mul] using And.intro (bounds (y x)).1 (tails (y x))
  apply macroReady Φ εw H hh (cΦ.of_le (by norm_num)) eb cw cb cv tail gap V₀ n h0 large recv t base width hw times near l u ξ k δ ηfit mₛ kp δp dsmall ηpos ηhalf la bu geom hr jet χ cχ compact edge kl ku ok e1 sm tailSmall slotSmall fit coreBounds anchor _ support deep
  intro x shoulder
  have xx : x∈Icc l u:=shoulder.elim (fun h=>⟨h.1,h.2.trans (ξI.1.trans (ξI.2.trans bu))⟩) (fun h=>⟨la.trans (ξI.1.trans (ξI.2.trans h.1)),h.2⟩)
  have remote : H≤|k*(x-ξ)|:=by
    rcases shoulder with h|h
    · have h₁:=mul_le_mul_of_nonneg_left h.2 kp.le
      change k*x≤k*(ξ-H/k) at h₁
      have eq : k*(ξ-H/k)=k*ξ-H:=by field_simp
      rw [eq] at h₁
      linarith only [neg_le_abs (k*(x-ξ)),h₁]
    · have h₂:=mul_le_mul_of_nonneg_left h.1 kp.le
      change k*(ξ+H/k)≤k*x at h₂
      have eq : k*(ξ+H/k)=k*ξ+H:=by field_simp
      rw [eq] at h₂
      linarith only [le_abs_self (k*(x-ξ)),h₂]
  exact sh M ((le_max_right ..).trans high) ht kp ku om Φ ψ cΦ cψ bounds tails center raw
    (fun z hz=>past x xx z (by rw [abs_of_nonneg (sub_nonneg.mpr hz.1)];change z-x≤M^(-1/3+s);linarith only [hz.2])) (pl.trans xx.1) ((add_le_add xx.2 (le_refl ℓ)).trans up)
    (flat x shoulder) curvature (wing.trans remote)

end KS.Stability
