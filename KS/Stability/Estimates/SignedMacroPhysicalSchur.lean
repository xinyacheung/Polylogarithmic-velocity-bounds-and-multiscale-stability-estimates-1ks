import KS.Stability.JointWalls.WeightedGeneration
import KS.Stability.JointWalls.StoppedFarFlow
import KS.Stability.Estimates.SignedMacroStoppedReceiver
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
set_option maxHeartbeats 2200000 in
/-- The clamped mother acts on the exact common state and physical ancestor
at both ends. Costs furnished by the stopping construction are the child
induction bound, the forward energy and the physical geometry. -/
theorem signed_macro_physical_schur {α g κ : ℝ} (hα : 0<α) (hg : 0<g ∧ g<1)
    (hκ₀ : 0≤κ) (hκ : 2*κ<α) (hE : 0<4/3-α-2*κ) :
    ∃ C m₀ K : ℝ,1≤C ∧ 1<m₀ ∧ 0≤K ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {m n : ℕ} (t : Fin (n+1) → ℝ) (T : Fin n → ℝ≥0) (M : Fin m → ℝ)
    (U : (j : Fin m) → (i : Fin n) → CanonicalWallCell φ hφ (t i.castSucc) (T i) (M j))
    (L D : Fin m → ℝ → ℝ) (mother : Fin m) (V₀ : ℝ) (N : ℕ)
    (j : Fin (N+1) → PhysicalFiniteHeightLayer φ hφ) (cert : ∀ i,ObservedAncestorProtection (j i))
    (base vm ℓ k W gain P Γ E₀ : ℝ),
    let a := t 0
    let b := t (Fin.last n)
    let Anc := jointWallPhysicalAncestor j
    let V := scaleAmplitude V₀ g N
    let A := fun c s => ancestorPhysical (Anc s) (L c s) (D c s)
    let F := fun c => wallForwardNodes (fun r => (U c r).S)
    let GN := fun c => jointWallConjugatedFlow (A c a) (A c b) (F c (Fin.last n))
    let grid := fun s => motherGridIndices (L mother s) (D mother s) (base+vm*s) ℓ
    let protect := fun u => ∀ i,JointWallStoppedProtection j cert (t i.castSucc) (T i).val
      (U mother i).l (U mother i).d (U mother i).v (U mother i).e u V k E₀
    1≤V₀ → m₀≤V → (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+α))) →
    (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) → (∀ i,1≤(j i).age) →
    1≤k → k^3=2*V → 0≤E₀ → 2*(C+E₀)≤Γ → 192≤P → 0≤gain → 0<ℓ →
    Monotone t → 0<a → (∀ i,t i.castSucc+(T i).val=t i.succ) →
    (∀ c i r,r∈Icc 0 (T i).val → let s := t i.castSucc+r
      L c s=(U c i).l+(U c i).v*r ∧ D c s=(U c i).d+(U c i).e*r) →
    (∀ c s,s∈Icc a b → 0<D c s) → Γ*k^4*(b-a)+gain+Real.log 2≤k*ℓ → protect vm →
    (∀ i∈grid b,∀ z∈grid a,(i-z).natAbs≤1 →
      ∃ Q : StoppedGridPair φ hφ L D mother a b base vm ℓ k i,
        W≤Q.W ∧ ‖GN Q.child‖≤Real.exp (-gain) ∧ protect Q.u ∧ 8*Γ*k^4*(b-a)≤k*Q.W ∧
        ∀ x : CellL2,∀ r : Fin n,
          let path := fun s => F Q.child s (ancestorExp (A Q.child a) x)
          let EF := fun s => ‖ancestorExp (-(A Q.child (t s))) (path s)‖^2
          let leaf := jointCanonicalLeaf (U Q.child r) (U mother r) (path r.castSucc) 0
          EF r.succ+(∫ z,(leaf.weightedChild Anc z)^2 ∂timeMeasure (T r))/P≤
            EF r.castSucc*Real.exp (Γ*k^4*(t r.succ-t r.castSucc))) →
    ‖GN mother‖≤9*(Real.exp (-gain)+144*P*K*Real.exp (-(k*W)/16)) := by
  obtain ⟨Cg,mg,hCg,hmg,gen⟩ := joint_wall_weighted_generation hα hg hκ₀ hκ hE
  obtain ⟨Cf,mf,hCf,hmf,far⟩ := joint_wall_stopped_far_flow hα hg hκ₀ hκ hE
  obtain ⟨ψ,B₁,B₂,h₁,h₂,der,zero,one,flat,d₁,d₂⟩ := joint_wall_unit_cut
  let K := max B₁ B₂
  have hK : 0≤K := h₁.trans (le_max_left ..)
  refine ⟨max Cg Cf,max mg mf,K,hCg.trans (le_max_left ..),hmg.trans_le (le_max_left ..),hK,?_⟩
  intro φ hφ m n t T M U L D mother V₀ N j cert base vm ℓ k W gain P Γ E₀ a b Anc V A F GN grid protect
    h0 hV wθ cap ages hk amp epos rate pref hB hℓ ord start clock chart wide gap motherSafe children
  have ab := ord (Fin.zero_le (Fin.last n))
  have kg := zero_le_one.trans hk
  have cgr : 2*(Cg+E₀)≤Γ := by linarith only [le_max_left Cg Cf,rate]
  have cf : Cf+E₀≤Γ := by
    have r := (le_max_right Cg Cf)
    linarith only [r,rate,hCf,epos]
  have hΓ := (show 0≤Cf+E₀ by positivity).trans cf
  let e := Γ*k^4*(b-a)
  have he : 0≤e := mul_nonneg (mul_nonneg hΓ (by positivity)) (sub_nonneg.mpr ab)
  have hp : 0≤P := by linarith only [pref]
  have Schur := signed_macro_stopped_receiver t T M U L D mother (Anc a) (Anc b)
    base vm ℓ k W gain P K e ord hℓ kg hB hp hK he
  dsimp only at Schur
  apply Schur wide gap
  · intro γ hγ q
    have gc : |-γ| ≤ k := by rcases hγ with rfl|rfl <;> simp [abs_of_nonneg kg]
    have H := far V₀ N j cert t T (M mother) (U mother) (L mother) (D mother) base vm (-γ) k E₀ h0
      ((le_max_right ..).trans hV) wθ cap ages hk amp gc epos start ord clock (chart mother) (wide mother) motherSafe q
    let tilt := fun s => (⟨fun y : ℝ => γ*(L mother s+D mother s*y-base-vm*s),by fun_prop⟩ : C(ℝ,ℝ))
    have weights (s : ℝ) : A mother s+jointWallDriftTilt (L mother s) (D mother s) s base vm (-γ)=A mother s-tilt s := by
      ext y
      change A mother s y+(-γ)*(L mother s+D mother s*y-(base+vm*s))=A mother s y-γ*(L mother s+D mother s*y-base-vm*s)
      ring
    change ‖ancestorExp (A mother a+_) ((F mother (Fin.last n)).adjoint q)‖≤
      Real.exp ((Cf+E₀)*k^4*(b-a))*‖ancestorExp (A mother b+_) q‖ at H
    rw [weights,weights] at H
    exact H.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right cf (by positivity)) (sub_nonneg.mpr ab))) (norm_nonneg _))
  · intro i hi z hz near
    obtain ⟨Q,lower,cin,qs,age,forward⟩ := children i hi z hz near
    refine ⟨Q,lower,cin,?_⟩
    let o := base+(i:ℝ)*ℓ+ℓ/2+(vm-Q.u)*b
    intro x y sx sy
    have hw := zero_lt_one.trans_le Q.floor
    have H := gen t T M U Q.child mother V₀ N j cert E₀ P Γ (L Q.child) (D Q.child) (L mother) (D mother)
      x y _ _ ψ o Q.u Q.W (Q.W/2) k k K K hw (by linarith) kg (by rw [abs_of_nonneg kg]) hk hK hK ord start clock
      der zero one flat (fun x => (d₁ x).trans (le_max_left ..)) (fun x => (d₂ x).trans (le_max_right ..))
      (fun r s hs => ⟨(chart Q.child r s hs).1,(chart Q.child r s hs).2,(chart mother r s hs).1,(chart mother r s hs).2⟩)
      (fun s hs => ⟨wide mother s hs,wide Q.child s hs⟩) Q.clip Q.speed sx sy (fun _ hz => le_of_lt hz) (by
        intro y hy
        change |L Q.child b+D Q.child b*y-(o+Q.u*b)|<Q.W/2 at hy
        exact ⟨by linarith only [(abs_lt.mp hy).1],by linarith only [(abs_lt.mp hy).2]⟩)
      h0 ((le_max_left ..).trans hV) wθ cap ages amp epos cgr pref qs (forward x)
    have sep : 1032*k^4*(Γ*(b-a)/129)≤k*Q.W := by linarith only [age]
    have price := separated_shell_cost k Q.W (Γ*(b-a)/129) K hk Q.floor hK sep
    rw [show 129*k^4*(Γ*(b-a)/129)=Γ*k^4*(b-a) by ring] at price
    have expb : Real.exp (Γ*k^4*(b-a)-k*(Q.W-Q.W/2))≤Real.exp (Γ*k^4*(b-a)-k*(Q.W/4)) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg kg hw.le]
    have pn : 0≤P*((6+k)*(K/Q.W)+2*(K/Q.W^2)) := by positivity
    have scale := mul_le_mul_of_nonneg_left price hp
    have paid : P*((6+k)*(K/Q.W)+2*(K/Q.W^2))*Real.exp (Γ*k^4*(b-a)-k*(Q.W-Q.W/2))≤
        144*P*K*Real.exp (-(k*Q.W)/16) :=
      (mul_le_mul_of_nonneg_left expb pn).trans (by nlinarith only [scale])
    exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right paid (norm_nonneg _)) (norm_nonneg _))

end KS.Stability