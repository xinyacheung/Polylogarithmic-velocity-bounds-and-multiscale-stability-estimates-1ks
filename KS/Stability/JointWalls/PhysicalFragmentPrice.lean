import KS.Stability.FiniteIntervals.HLActualTerminalPrice
import KS.Stability.JointWalls.PhysicalChildSlices
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Price an actual contiguous child fragment using the very same canonical
cells and augmented ancestry. The exponent is proportional to the elapsed
time of the fragment, never to the full mother window. -/
theorem joint_wall_physical_fragment_price {κ d α : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤d) (budget : 4+κ<d*(κ/2000)) (ha : 0<α) :
    ∃ Γ₀ m : ℝ,0≤Γ₀ ∧ 1<m ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {M : ℝ} {N : ℕ},
    ∀ (V₀ : ℝ) (n : ℕ),let A:=scaleAmplitude V₀ (κ/2000)
    ∀ (p : (i : Fin (n+1)) → HLProtectedReceiver φ hφ (A i.val) d α)
    (t : Fin (N+1) → ℝ) (T : Fin N → ℝ≥0)
    (U : (i : Fin N) → CanonicalWallCell φ hφ (t i.castSucc) (T i) M)
    (L D : ℝ → ℝ) (k pref Γ stop : ℝ) (start finish : Fin (N+1)),
    let Anc:=jointWallPhysicalAncestor (fun i=>(p i).layer)
    let B:=fun i=>ancestorPhysical (Anc (t i)) (L (t i)) (D (t i))
    let e:=Fin.last N
    let H:=t finish-t start
    let X:=jointWallConjugatedFlow (B start) (B finish) (jointWallSlice (fun i=>(U i).S) start finish)
    1≤V₀ → m≤A n → A n≤stop → 1≤k → k^3=2*A n → 192≤pref → Γ₀≤Γ →
    start≤finish → Monotone t → 0<t 0 → (∀ i,t i.castSucc+(T i).val=t i.succ) →
    (∀ i r,r∈Icc 0 (T i).val → L (t i.castSucc+r)=(U i).l+(U i).v*r ∧ D (t i.castSucc+r)=(U i).d+(U i).e*r) →
    (∀ s∈Icc (t 0) (t e),0<D s) →
    (∀ i, |(U i).v| * (T i).val≤1 ∧ |(U i).v+(U i).e| * (T i).val≤1) →
    (∀ i t',t'∈Icc (t 0) (t e) → t'∈Icc (p i).start (p i).finish) →
    (∀ i j r,r∈Icc 0 (T i).val → ∀ x∈Icc ((U i).l+(U i).v*r) ((U i).l+(U i).v*r+((U i).d+(U i).e*r)),
       |x-(p j).center (t i.castSucc+r)|≤3*(p j).width) →
    ‖X‖≤Real.exp (Γ*(2*stop)^(4/3:ℝ)/2*H) := by
  obtain ⟨Γ₀,m,gp,hm,go⟩:=finite_HL_actual_terminal_price hk hk₁ D1 budget ha
  refine ⟨Γ₀,m,gp,hm,?_⟩
  intro φ hφ M N V₀ n A p t T U L D k pref Γ stop start finish Anc B e H X V1 active low k1 cube pref0 price sf ord pos clock charts wide small times strip
  have le : start.val≤finish.val:=sf
  let z:=finish.val-start.val
  let node:=fun i : Fin (z+1)=>(⟨start.val+i.val,by dsimp only [z] at i;omega⟩ : Fin (N+1))
  let ix:=fun i : Fin z=>(⟨start.val+i.val,by dsimp only [z] at i;omega⟩ : Fin N)
  let c:=fun i=>t (node i)
  have st : c 0=t start:=congrArg t (Fin.ext (Nat.add_zero _))
  have en : c (Fin.last z)=t finish:=by apply congrArg t;apply Fin.ext;change start.val+(finish.val-start.val)=finish.val;omega
  have mono : Monotone c:=ord.comp (fun i j h=>by change start.val+i.val≤start.val+j.val;exact Nat.add_le_add_left h _)
  have dt (i : Fin z) : c i.castSucc+(T (ix i)).val=c i.succ:=by
    have eqt : node i.succ=(ix i).succ:=by apply Fin.ext;change start.val+(i.val+1)=start.val+i.val+1;omega
    change t (ix i).castSucc+(T (ix i)).val=t (node i.succ);rw [eqt,clock]
  have sub : Icc (c 0) (c (Fin.last z))⊆Icc (t 0) (t e):=by
    rw [st,en];exact Icc_subset_Icc (ord (Fin.zero_le _)) (ord (Fin.le_last _))
  have pay:=go V₀ n p c (fun i=>T (ix i)) (fun i=>U (ix i)) L D k pref Γ stop
    V1 active low k1 cube pref0 price mono (pos.trans_le (ord (Fin.zero_le _))) dt
    (fun i=>charts (ix i)) (fun s hs=>wide s (sub hs)) (fun i=>small (ix i))
    (fun i ts ht=>times i ts (sub ht)) (fun i j=>strip (ix i) j)
  have Y:=pay.2
  change ‖jointWallConjugatedFlow
    (ancestorPhysical (Anc (c 0)) (L (c 0)) (D (c 0)))
    (ancestorPhysical (Anc (c (Fin.last z))) (L (c (Fin.last z))) (D (c (Fin.last z))))
    (wallForwardNodes (fun i=>(U (ix i)).S) (Fin.last z))‖≤Real.exp (Γ*(2*stop)^(4/3:ℝ)/2*(c (Fin.last z)-c 0)) at Y
  rw [st,en] at Y
  exact Y
end KS.Stability