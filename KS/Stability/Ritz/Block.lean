import KS.Stability.Ritz.State
namespace KS.Stability
namespace RitzState
def scan (c : ℤ) (i : ℕ) (rows : List RitzCell) (tail : RitzState) : Option RitzState :=
  match rows with
  | [] => some tail
  | h::hs => do
      let s←scan c (i+1) hs tail
      s.step c i h
theorem scan_append (c : ℤ) (i : ℕ) (left right : List RitzCell) (s : RitzState) :
    scan c i (left++right) s=(scan c (i+left.length) right s).bind (scan c i left) := by
  induction left generalizing i with
  | nil => simp [scan]
  | cons h hs ih =>
    simp only [List.cons_append,scan,List.length_cons,ih]
    rw [show i+1+hs.length=i+(hs.length+1) by omega]
    cases scan c (i+(hs.length+1)) right s <;> rfl
noncomputable def work (c : ℤ) (i : ℕ) (rows : List RitzCell) (f : ℕ→ℝ) (m : RitzVec)
    (tail : RitzState) : ℝ :=
  match rows with
  | [] => -ritzB (ritzRealMat ritzDen tail.mat) m m
  | h::hs =>
      let u:=ritzRealVec ritzDen (ritzInputU c i h)
      let v:=ritzRealVec ritzDen (ritzInputV i h)
      let d:ℝ:=(ritzInputD c h:ℝ)/ritzDen
      d*(f i)^2+2*f i*ritzDot u m+work c (i+1) hs f (fun k=>m k+f i*v k) tail
theorem scan_certifies (c : ℤ) (i : ℕ) (rows : List RitzCell) (f : ℕ→ℝ)
    (m : RitzVec) (t s : RitzState) (ok : scan c i rows t=some s) :
    -ritzB (ritzRealMat ritzDen s.mat) m m≤work c i rows f m t := by
  induction rows generalizing i m s with
  | nil => simp [scan] at ok;subst s;exact le_rfl
  | cons h hs ih =>
    cases E : scan c (i+1) hs t with
    | none => simp [scan,E] at ok
    | some a =>
      have step : a.step c i h=some s := by simpa [scan,E] using ok
      let u:=ritzRealVec ritzDen (ritzInputU c i h)
      let v:=ritzRealVec ritzDen (ritzInputV i h)
      let d:ℝ:=(ritzInputD c h:ℝ)/ritzDen
      let A:=ritzRealMat ritzDen a.mat
      let B:=ritzRealMat ritzDen s.mat
      let next:=fun k=>m k+f i*v k
      have symA (k l : Fin 3) : A k l=A l k := by dsimp [A,ritzRealMat];rw [symmetric a k l]
      have update:=ritz_update A m v (f i) symA
      have K:=step_correct step
      have H:=shock_ritz_pivot (P:=0) (v:=f i) K.1 (K.2 m)
        (Q:=d*(f i)^2+2*f i*ritzDot u m-ritzB A next next) (by
          change (d-ritzB A v v)*(f i)^2+2*f i*(ritzDot u m-ritzB A v m)-ritzB A m m≤_
          change ritzB A next next=_ at update
          rw [update];ring_nf; exact le_rfl)
      have I:=ih (i+1) next a E
      change -ritzB B m m≤d*(f i)^2+2*f i*ritzDot u m+work c (i+1) hs f next t
      linarith only [H,I]

end RitzState
end KS.Stability
