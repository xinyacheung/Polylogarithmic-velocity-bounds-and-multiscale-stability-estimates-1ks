import KS.Stability.Estimates.PositiveMildThirdDerivativeLift
open Set MeasureTheory SchwartzMap LineDeriv
open scoped NNReal ContDiff Topology
namespace KS.Stability

/-- Iterated Leibniz rule in H²; the recursion retains each of the two product
terms at every derivative and thereby all binomial multiplicities. -/
noncomputable def squareJet (U : ℕ → H2) : ℕ → ℕ → ℕ → H2
  | 0,i,j => h2Mul (U i) (U j)
  | n+1,i,j => squareJet U n (i+1) j + squareJet U n i (j+1)

theorem reverse_joint_square_jet_congr (U V : ℕ → H2) (N : ℕ)
    (eq : ∀ i≤N,U i=V i) (n i j : ℕ) (h : i+j+n≤N) :
    squareJet U n i j=squareJet V n i j := by
  induction n generalizing i j with
  | zero => simp [squareJet,eq i (by omega),eq j (by omega)]
  | succ n ih => simp only [squareJet,ih (i+1) j (by omega),ih i (j+1) (by omega)]

theorem reverse_joint_square_jet_continuous {α : Type*} [TopologicalSpace α]
    (U : ℕ → C(α,H2)) (n i j : ℕ) :
    Continuous (fun t => squareJet (fun z => U z t) n i j) := by
  induction n generalizing i j with
  | zero => exact (h2Mul.continuous.comp (U i).continuous).clm_apply (U j).continuous
  | succ n ih => exact (ih (i+1) j).add (ih i (j+1))

noncomputable def squareJetCurve {α : Type*} [TopologicalSpace α]
    (U : ℕ → C(α,H2)) (n : ℕ) : C(α,H2) :=
  ⟨_,reverse_joint_square_jet_continuous U n 0 0⟩

private theorem product (U V U' V' : H2)
    (u : h2ToL2 U'=h2D1 U) (v : h2ToL2 V'=h2D1 V) :
    h2D1 (h2Mul U V)=h2ToL2 (h2Mul U' V+h2Mul U V') := by
  rw [h2D1_h2Mul,map_add]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (h2ToL2 (h2Mul U' V)) (h2ToL2 (h2Mul U V')),
    coeFn_h2ToL2_h2Mul U' V,coeFn_h2ToL2_h2Mul U V',coeFn_h2Product1 U V] with x h₀ h₁ h₂ h₃
  simp only [h₀,h₁,h₂,h₃,Pi.add_apply,u,v]

theorem reverse_joint_square_jet_deriv (U : ℕ → H2) (N : ℕ)
    (eq : ∀ i<N,h2ToL2 (U (i+1))=h2D1 (U i)) (n i j : ℕ)
    (bound : i+j+n<N) :
    h2D1 (squareJet U n i j)=h2ToL2 (squareJet U (n+1) i j) := by
  induction n generalizing i j with
  | zero => exact product _ _ _ _ (eq i (by omega)) (eq j (by omega))
  | succ n ih =>
    change h2D1 (squareJet U n (i+1) j + squareJet U n i (j+1))=_
    rw [map_add,ih (i+1) j (by omega),ih i (j+1) (by omega),←map_add]
    rfl
end KS.Stability

