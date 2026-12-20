import KS.Stability.Ritz.Block
import KS.Stability.Ritz.FiniteGalerkin
open Finset
namespace KS.Stability.RitzState
noncomputable def nominalU (c : ℤ) (i : ℕ) (h : RitzCell) :=
  ritzRealVec ritzDen (ritzInputU c i h)
noncomputable def nominalV (i : ℕ) (h : RitzCell) :=
  ritzRealVec ritzDen (ritzInputV i h)
noncomputable def nominalD (c : ℤ) (h : RitzCell) : ℝ := (ritzInputD c h:ℝ)/ritzDen
theorem work_finite (c : ℤ) (H : ℕ→RitzCell) (f : ℕ→ℝ) (M : ℕ→RitzVec)
    (advance : ∀ i,M (i+1)=fun k=>M i k+f i*nominalV i (H i) k)
    (i N : ℕ) (rows : List RitzCell) (tail : RitzState)
    (ids : rows=List.ofFn (fun k : Fin N=>H (i+k.val))) :
    work c i rows f (M i) tail =
      (∑ j∈range N,(nominalD c (H (i+j))*(f (i+j))^2+2*f (i+j)*ritzDot (nominalU c (i+j) (H (i+j))) (M (i+j))))-
        ritzB (ritzRealMat ritzDen tail.mat) (M (i+N)) (M (i+N)) := by
  subst rows
  induction N generalizing i with
  | zero => simp [work]
  | succ N ih =>
    rw [List.ofFn_succ];simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
    have idx (k : ℕ) : i+(k+1)=i+1+k := by omega
    have eqL : (fun k : Fin N=>H (i+(k.val+1)))=(fun k : Fin N=>H (i+1+k.val)) := by funext k;rw [idx k.val]
    have A:=advance i
    unfold nominalV at A
    rw [eqL,work,←A,ih (i+1),sum_range_succ']
    simp only [Nat.add_zero,nominalU,nominalD]
    have rem (k : ℕ) : i+(k+1)=i+1+k := idx k
    simp_rw [show ∀ k : ℕ,i+1+k=i+(k+1) by intro k;omega]
    ring
theorem nominal_price (c : ℤ) (H : ℕ→RitzCell) (N : ℕ) (rows : List RitzCell) (f : ℕ→ℝ)
    (ids : rows=List.ofFn (fun k : Fin N=>H k.val)) (s : RitzState) (ok : scan c 0 rows zero=some s) :
    let a:=ritzNominal
    let g:=fun i:ℕ=>(i:ℝ)/128
    let value:= (47/50)*(∑ i∈range N,a (H i).w*(f i)^2)+(∑ i∈range N,a (H i).z*(f i)^2)+
      2*(∑ i∈range N,∑ j∈range i,(a (H i).x+(g i-(g j+1/256))*a (H i).y)*f i*f j)-
        (∑ i∈range N,a (H i).b*f i)^2/(a c)
    0<a c → 0≤value := by
  intro a g value cp
  let m:=fun i k=>∑ j∈range i,f j*nominalV j (H j) k
  have law (i : ℕ) : m (i+1)=fun k=>m i k+f i*nominalV i (H i) k := by funext k;simp [m,sum_range_succ]
  have F:=work_finite c H f m law 0 N rows zero (by simpa using ids)
  have S:=scan_certifies c 0 rows f (m 0) zero s ok
  rw [F] at S
  have zm (i j : Fin 3) : zero.mat i j=0 := by fin_cases i <;> fin_cases j <;> rfl
  have empty : m 0=fun _=>0 := by funext k;simp [m]
  simp only [empty,Nat.zero_add,ritzB,ritzRealMat,zm,Int.cast_zero,zero_div,mul_zero,zero_mul,sum_const_zero,neg_zero,sub_zero] at S
  have E:=ritz_galerkin_channels N (fun i=>a (H i).x) (fun i=>a (H i).y) (fun i=>a (H i).z)
    g (fun i=>g i+1/256) (fun i=>a (H i).w) (fun i=>a (H i).b) f (a c) (47/50) cp
  apply (mul_nonneg_iff_of_pos_left cp).mp
  change 0≤a c*value
  rw [←show (∑ i∈range N,((a c*((47/50)*a (H i).w+a (H i).z)-(a (H i).b)^2)*(f i)^2+
      2*f i*ritzDot (![a c*(a (H i).x+g i*a (H i).y),-(a c*a (H i).y),-a (H i).b])
        (fun k=>∑ j∈range i,f j*(![1,g j+1/256,a (H j).b] k))))=a c*value from E]
  have HN (i : ℕ):=ritz_grid_encoding c i (H i)
  have hu (i : ℕ) : nominalU c i (H i)=_ := (HN i).1
  have hv (i : ℕ) : nominalV i (H i)=_ := (HN i).2.1
  have hd (i : ℕ) : nominalD c (H i)=_ := (HN i).2.2
  simpa only [m,hu,hv,hd] using S

end KS.Stability.RitzState