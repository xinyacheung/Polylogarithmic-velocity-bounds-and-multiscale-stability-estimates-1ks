import KS.Stability.Ritz.IntegerInflation
import KS.Stability.Ritz.DiagonalCertificate
open Finset
namespace KS.Stability
abbrev RitzIVec := Fin 3→ℤ
abbrev RitzIMat := Fin 3→Fin 3→ℤ
def ritzIPivot (D d : ℤ) (S : RitzIMat) (v : RitzIVec) :=
  d*D^2-∑ i,∑ j,S i j*v i*v j
def ritzIRes (D : ℤ) (S : RitzIMat) (u v : RitzIVec) (i : Fin 3) :=
  u i*D-∑ j,S j i*v j
def ritzIUpdate (S : RitzIMat) (r : RitzIVec) (p : ℤ) (i j : Fin 3) :=
  S i j+r i*r j/p+(if i=j then 3 else 0)
noncomputable def ritzRealVec (D : ℤ) (v : RitzIVec) : RitzVec := fun i=>(v i:ℝ)/D
noncomputable def ritzRealMat (D : ℤ) (S : RitzIMat) : RitzMat := fun i j=>(S i j:ℝ)/D
theorem ritz_integer_row (D d : ℤ) (S : RitzIMat) (u v : RitzIVec)
    (dp : 0<D) (sy : ∀ i j,S i j=S j i) :
    let N:=ritzIPivot D d S v
    let r:=ritzIRes D S u v
    let T:=ritzIUpdate S r N
    let U:=ritzRealVec D u
    let V:=ritzRealVec D v
    let A:=ritzRealMat D S
    let B:=ritzRealMat D T
    let p:=(d:ℝ)/D-ritzB A V V
    0<N → 0<p ∧ ∀ x,(ritzDot U x-ritzB A V x)^2≤p*(ritzB B x x-ritzB A x x) := by
  intro N r T U V A B p hp
  have P : (0:ℝ)<D := by exact_mod_cast dp
  have np : (0:ℝ)<N := by exact_mod_cast hp
  have scaled : p=(N:ℝ)/(D:ℝ)^3 := by
    dsimp [p,N,A,V,ritzB,ritzRealMat,ritzRealVec,ritzIPivot]
    simp only [Fin.sum_univ_three];push_cast;field_simp [P.ne']
  have res (i : Fin 3) : U i-∑ j,A j i*V j=(r i:ℝ)/(D:ℝ)^2 := by
    dsimp [U,A,V,r,ritzRealMat,ritzRealVec,ritzIRes]
    simp only [Fin.sum_univ_three];push_cast;field_simp [P.ne']
  let E:=fun i j=>N*(T i j-S i j)-r i*r j
  have err (i j : Fin 3) : p*(B i j-A i j)-(U i-∑ k,A k i*V k)*(U j-∑ k,A k j*V k)=(E i j:ℝ)/(D:ℝ)^4 := by
    rw [scaled,res,res];dsimp only [E,B,A,ritzRealMat];push_cast;field_simp [P.ne']
  have symA (i j : Fin 3) : A i j=A j i := by dsimp [A,ritzRealMat];rw [sy i j]
  have symB (i j : Fin 3) : B i j=B j i := by
    dsimp [B,T,ritzRealMat,ritzIUpdate];rw [sy i j,mul_comm (r i)];by_cases h : i=j
    · subst j;rfl
    · simp [h,Ne.symm h]
  have K:=ritz_integer_inflation N hp (r 0) (r 1) (r 2)
  have changeE (i j : Fin 3) : E i j=N*(r i*r j/N+(if i=j then 3 else 0))-r i*r j := by dsimp [E,T,ritzIUpdate];ring
  have DD : |E 0 1|+|E 0 2|≤E 0 0 ∧ |E 0 1|+|E 1 2|≤E 1 1 ∧ |E 0 2|+|E 1 2|≤E 2 2 := by
    simpa [changeE] using K
  refine ⟨scaled ▸ div_pos np (pow_pos P 3),?_⟩
  apply ritz_check_square A B U V ((d:ℝ)/D) symA symB
  all_goals change abs (p*(_-_)-_*_)+abs (p*(_-_)-_*_)≤p*(_-_)-_*_
  all_goals simp only [err,abs_div,abs_of_pos (pow_pos P 4),←add_div,div_le_div_iff_of_pos_right (pow_pos P 4)]
  · exact_mod_cast DD.1
  · exact_mod_cast DD.2.1
  · exact_mod_cast DD.2.2

end KS.Stability
