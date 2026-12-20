import KS.Stability.Ritz.BinnedRates
import KS.Stability.Ritz.ModeDerivatives
open Finset
namespace KS.Stability
noncomputable def ritzBins (i j : ℕ) (a b : ℕ→ℂ) (k : ℕ) :=
  ∑ s : Fin (i+1),∑ t : Fin (j+1),if s.val+t.val=k then a s.val*b t.val else 0
theorem ritz_bin_product (z : ℂ) (i j : ℕ) (a b : ℕ→ℂ) (x : ℝ) :
    ritzBinValue z (ritzBins i j a b) (i+j) 0 x =
    ritzBinValue z a i 0 x*ritzBinValue z b j 0 x := by
  let f:=fun (n k : ℕ)=>Complex.exp (-ritzRate z n k*(x:ℂ))
  have V (v : ℕ→ℂ) (n : ℕ) : ritzBinValue z v n 0 x=∑ k : Fin (n+1),v k.val*f n k.val := by simp [ritzBinValue,RitzMode.eval,f]
  simp only [V,ritzBins,sum_mul,mul_sum,ite_mul,zero_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl;intro s _
  rw [sum_comm]
  apply sum_congr rfl;intro t _
  let k : Fin (i+j+1):=⟨s.val+t.val,by have := s.isLt;have :=t.isLt;omega⟩
  have eq (h : Fin (i+j+1)) : s.val+t.val=h.val ↔ h=k := by exact ⟨fun E=>Fin.ext E.symm,fun E=>by subst h;rfl⟩
  simp only [eq,sum_ite_eq',mem_univ,ite_true]
  have F : f (i+j) k.val=f i s.val*f j t.val := by
    dsimp [f,k];rw [ritz_rate_add _ (by have :=s.isLt;omega) (by have :=t.isLt;omega),show ∀ a b : ℂ,-(a+b)*(x:ℂ)= -a*x + -b*x by intros;ring,Complex.exp_add]
  rw [F];ring
theorem ritz_bin_jets (z : ℂ) (a : ℕ→ℂ) (n j : ℕ) (x : ℝ) :
    HasDerivAt (fun y=>ritzBinValue z a n j y) (ritzBinValue z a n (j+1) x) x := by
  exact HasDerivAt.fun_sum (fun k _=>RitzMode.eval_deriv ⟨a k.val,ritzRate z n k.val⟩ j x)

end KS.Stability
