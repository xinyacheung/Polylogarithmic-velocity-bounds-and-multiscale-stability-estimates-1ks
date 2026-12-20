import KS.Stability.JointWalls.PhysicalSchur
import KS.Stability.JointWalls.PhysicalChildCriterion
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
set_option maxHeartbeats 1500000 in
/-- A genuine deep or shallow channel is chosen separately for every near
receiver of a single mother. Only shallow channels insert a child layer. -/
theorem joint_wall_actual_mixed_step {α g κ : ℝ} (hα : 0<α) (hg : 0<g ∧ g<1)
    (hκ₀ : 0≤κ) (hκ : 2*κ<α) (hE : 0<4/3-α-2*κ) :
    ∃ C m₀ K : ℝ,1≤C ∧ 1<m₀ ∧ 0≤K ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
    {m n : ℕ} (t : Fin (n+1) → ℝ) (T : Fin n → ℝ≥0) (M : Fin m → ℝ)
    (U : (j : Fin m) → (i : Fin n) → CanonicalWallCell φ hφ (t i.castSucc) (T i) (M j))
    (L D : Fin m → ℝ → ℝ) (mother : Fin m) (V₀ : ℝ) (N : ℕ)
    (j : Fin (N+1) → PhysicalFiniteHeightLayer φ hφ) (cert : ∀ i,ObservedAncestorProtection (j i))
    (base vm ℓ k W P Γ E₀ d ct childRate rough : ℝ),
    let a := t 0
    let b := t (Fin.last n)
    let Anc := jointWallPhysicalAncestor j
    let V := scaleAmplitude V₀ g N
    let v := V^(1-g)
    let h := ct*v^(d-κ)
    let q := rough*V^(4/3:ℝ)
    let B := childRate*(b-a)+v^(d+4/3-α)/4+q*h
    let A := fun c s => ancestorPhysical (Anc s) (L c s) (D c s)
    let F := fun c => wallForwardNodes (fun r => (U c r).S)
    let GN := fun c => jointWallConjugatedFlow (A c a) (A c b) (F c (Fin.last n))
    let grid := fun s => motherGridIndices (L mother s) (D mother s) (base+vm*s) ℓ
    let protect := fun u => ∀ i,JointWallStoppedProtection j cert (t i.castSucc) (T i).val
      (U mother i).l (U mother i).d (U mother i).v (U mother i).e u V k E₀
    1≤V₀ → m₀≤V → (∀ i,(j i).θ=(scaleAmplitude V₀ g i.val)^(-(2/3+α))) →
    (∀ i,((j i).L : ℝ)≤scaleAmplitude V₀ g i.val) → (∀ i,1≤(j i).age) →
    1≤k → k^3=2*V → 0≤E₀ → 2*(C+E₀)≤Γ → 192≤P → 0<ct → 0≤childRate → 0≤rough → 0<ℓ →
    Monotone t → 0<a → (∀ i,t i.castSucc+(T i).val=t i.succ) →
    (∀ c i r,r∈Icc 0 (T i).val → let s := t i.castSucc+r
      L c s=(U c i).l+(U c i).v*r ∧ D c s=(U c i).d+(U c i).e*r) →
    (∀ c s,s∈Icc a b → 0<D c s) → Γ*k^4*(b-a)+Real.log 2≤k*ℓ → protect vm →
    (∀ i∈grid b,∀ z∈grid a,(i-z).natAbs≤1 →
      ∃ Q : StoppedGridPair φ hφ L D mother a b base vm ℓ k i,
        W≤Q.W ∧ (‖GN Q.child‖≤Real.exp (childRate*(b-a)) ∨ JointWallChildSlices (φ:=φ) (hφ:=hφ) (fun r => (U Q.child r).S) t Anc (L Q.child) (D Q.child) v α d childRate q h) ∧ protect Q.u ∧ 8*Γ*k^4*(b-a)≤k*Q.W ∧
        ∀ x : CellL2,∀ r : Fin n,
          let path := fun s => F Q.child s (ancestorExp (A Q.child a) x)
          let EF := fun s => ‖ancestorExp (-(A Q.child (t s))) (path s)‖^2
          let leaf := jointCanonicalLeaf (U Q.child r) (U mother r) (path r.castSucc) 0
          EF r.succ+(∫ z,(leaf.weightedChild Anc z)^2 ∂timeMeasure (T r))/P≤
            EF r.castSucc*Real.exp (Γ*k^4*(t r.succ-t r.castSucc))) →
    ‖GN mother‖≤Real.exp (B+Real.log (9+432*P*K*Real.exp (-(k*W)/16))) := by
  obtain ⟨C,m₀,K,hC,hm,hK,step⟩ := joint_wall_physical_schur hα hg hκ₀ hκ hE
  refine ⟨C,m₀,K,hC,hm,hK,?_⟩
  intro φ hφ m n t T M U L D mother V₀ N j cert base vm ℓ k W P Γ E₀ d ct childRate rough
    a b Anc V v h q B A F GN grid protect h0 hV wθ cap ages hk amp epos rate pref ctpos hr hq hℓ ord start clock chart wide gap motherSafe children
  have v0 : 0<v := Real.rpow_pos_of_pos ((zero_lt_one.trans hm).trans_le hV) _
  have ab : a≤b := ord (Fin.zero_le (Fin.last n))
  have tpos : 0<h := mul_pos ctpos (Real.rpow_pos_of_pos v0 _)
  have qpos : 0≤q := mul_nonneg hq (Real.rpow_nonneg ((zero_lt_one.trans hm).trans_le hV).le _)
  have Bpos : 0≤B := add_nonneg (add_nonneg (mul_nonneg hr (sub_nonneg.mpr ab)) (div_nonneg (Real.rpow_nonneg v0.le _) (by norm_num))) (mul_nonneg qpos tpos.le)
  apply step t T M U L D mother V₀ N j cert base vm ℓ k W B P Γ E₀ h0 hV wθ cap ages hk amp epos rate pref Bpos hℓ ord start clock chart wide gap motherSafe
  intro i hi z hz near
  obtain ⟨Q,lower,sub,safe,time,forward⟩ := children i hi z hz near
  refine ⟨Q,lower,?_,safe,time,forward⟩
  rcases sub with deep|shallow
  · apply deep.trans (Real.exp_le_exp.mpr ?_)
    exact (le_add_of_nonneg_right (div_nonneg (Real.rpow_nonneg v0.le _) (by norm_num))).trans (le_add_of_nonneg_right (mul_nonneg qpos tpos.le))
  · exact joint_wall_child_slices_price (fun r => (U Q.child r).S) t Anc (L Q.child) (D Q.child) v α d childRate q h v0 hr qpos ord shallow
end KS.Stability
