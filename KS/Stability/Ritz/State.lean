import KS.Stability.Ritz.IntegerRow
import KS.Stability.Ritz.GridEncoding
namespace KS.Stability
structure RitzState where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  deriving Inhabited, DecidableEq, Repr
namespace RitzState
def mat (s : RitzState) : RitzIMat :=
  ![![s.a,s.b,s.c],![s.b,s.d,s.e],![s.c,s.e,s.f]]
def zero : RitzState := ⟨0,0,0,0,0,0⟩
theorem symmetric (s : RitzState) (i j : Fin 3) : s.mat i j=s.mat j i := by
  fin_cases i <;> fin_cases j <;> rfl
def ofMat (S : RitzIMat) : RitzState := ⟨S 0 0,S 0 1,S 0 2,S 1 1,S 1 2,S 2 2⟩
theorem mat_ofMat (S : RitzIMat) (sy : ∀ i j,S i j=S j i) : (ofMat S).mat=S := by
  funext i j;fin_cases i <;> fin_cases j <;> first | rfl | apply sy
def step (s : RitzState) (c : ℤ) (i : ℕ) (h : RitzCell) : Option RitzState :=
  let v:=ritzInputV i h
  let u:=ritzInputU c i h
  let N:=ritzIPivot ritzDen (ritzInputD c h) s.mat v
  let r:=ritzIRes ritzDen s.mat u v
  if 0<N then some (ofMat (ritzIUpdate s.mat r N)) else none
set_option exponentiation.threshold 512 in
theorem step_correct {s t : RitzState} {c : ℤ} {i : ℕ} {h : RitzCell}
    (ok : s.step c i h=some t) :
    let A:=ritzRealMat ritzDen s.mat
    let B:=ritzRealMat ritzDen t.mat
    let U:=ritzRealVec ritzDen (ritzInputU c i h)
    let V:=ritzRealVec ritzDen (ritzInputV i h)
    let p:=(ritzInputD c h:ℝ)/ritzDen-ritzB A V V
    0<p ∧ ∀ x,(ritzDot U x-ritzB A V x)^2≤p*(ritzB B x x-ritzB A x x) := by
  unfold step at ok;dsimp only at ok
  split at ok
  · rename_i hp
    obtain rfl:=Option.some.inj ok
    have H:=ritz_integer_row ritzDen (ritzInputD c h) s.mat (ritzInputU c i h)
      (ritzInputV i h) (by norm_num [ritzDen]) s.symmetric hp
    apply (show _ from ?_)
    rw [mat_ofMat]
    · exact H
    · intro a b
      unfold ritzIUpdate;rw [s.symmetric a b,mul_comm (ritzIRes ritzDen s.mat (ritzInputU c i h) (ritzInputV i h) a)]
      by_cases h : a=b
      · subst b;rfl
      · simp [h,Ne.symm h]
  · contradiction

end RitzState
end KS.Stability