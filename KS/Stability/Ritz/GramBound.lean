import KS.Stability.Ritz.GramPrice
import KS.Stability.Ritz.GramCosts
open Finset Complex Metric
namespace KS.Stability.RitzGram
set_option maxHeartbeats 1500000
open RitzFiniteFields ShotIntBox

noncomputable def tri (N:ℕ) (f:ℕ→ℕ→ℝ):ℝ:=∑ n∈range N,∑ k:Fin (n+1),f n k.val
private theorem tri_add (N:ℕ) (a b:ℕ→ℕ→ℝ) :
    tri N (fun n k=>a n k+b n k)=tri N a+tri N b:=by simp [tri,sum_add_distrib]
private theorem tri_lmul (N:ℕ) (u:ℝ) (a:ℕ→ℕ→ℝ) :
    tri N (fun n k=>u*a n k)=u*tri N a:=by simp only [tri,mul_sum]
private theorem tri_rmul (N:ℕ) (a:ℕ→ℕ→ℝ) (u:ℝ) :
    tri N (fun n k=>a n k*u)=tri N a*u:=by simp only [tri,sum_mul]
private theorem tri_nat (N:ℕ) (a:ℕ→ℕ→ℤ):
    tri N (fun n k=>(a n k:ℝ))=(sumZ N a:ℝ):=by simp only [tri,sumZ_eq,Int.cast_sum]
private theorem tri_low (f:ℕ→ℕ→ℝ):
    tri 33 (fun n k=>if n<11 then f n k else 0)=tri 11 f := by
  let g:=fun n=>∑ k:Fin (n+1),if n<11 then f n k.val else 0
  have E:(∑ n∈range 11,g n)=(∑ n∈range 33,g n):=by
    apply sum_subset (range_mono (by decide : 11≤33));intro n _ h
    simp [g,show ¬n<11 from fun t=>h (mem_range.mpr t)]
  rw [←show (∑ n∈range 33,g n)=tri 33 (fun n k=>if n<11 then f n k else 0) from rfl,←E]
  apply sum_congr rfl;intro n hn;simp [g,mem_range.mp hn]
private theorem tri_mono {N:ℕ} (a b:ℕ→ℕ→ℝ) (le:∀ n<N,∀ k:Fin (n+1),a n k.val≤b n k.val):
    tri N a≤tri N b:=sum_le_sum (fun n hn=>sum_le_sum (fun k _=>le n (mem_range.mp hn) k))

theorem gram_le_fee {r ε:ℝ} (ep:0≤ε) (small:ε≤1/10^19) (rl:99/100≤r) (ru:r≤1) (rt:r^3+ε*r=1)
    {p:ℝ×ℝ} (hp:p∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ)) (a c:Col) (j:ℕ) :
    let z:ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    gram ε z (shotArg p) a c j≤fee a c j := by
  intro z
  let A:=col ε z (shotArg p) a
  let C:=col ε z (shotArg p) c
  let P:ℝ:=shotScale
  let alpha:ℝ:=(j.factorial:ℝ)/5^(j+1)
  let W:=fun (d:Col) n k=>(weight d n k:ℝ)/P
  let D:=fun (d:Col) n k=>if 10<n then W d n k else 0
  let H:=fun n k m l=>pairMoment (A n k) (ritzRate z n k) (C m l) (ritzRate z m l) j
  let L:=fun n k m l=>if n<11 then (if m<11 then (lowPair a c j n k m l:ℝ)/P else 0) else 0
  have p0:0<P:=by norm_num [P,shotScale]
  have alpha0:0≤alpha:=by dsimp only [alpha];positivity
  have maj (d:Col) (n:ℕ) (hn:n<33) (k:Fin (n+1)):
      ‖col ε z (shotArg p) d n k.val‖≤W d n k.val := by
    apply (le_div_iff₀ p0).mpr
    have q:=(norm_bounds (box_holds ep small rl ru rt hp d n (by omega) k)).2
    change P*‖col ε z (shotArg p) d n k.val‖≤(weight d n k.val:ℝ) at q
    rw [mul_comm];exact q
  have wz (d:Col) (n:ℕ) (hn:n<33) (k:Fin (n+1)):0≤W d n k.val:=(norm_nonneg _).trans (maj d n hn k)
  have both (n:ℕ) (hn:n<33) (k:Fin (n+1)) (m:ℕ) (hm:m<33) (l:Fin (m+1)):
      H n k.val m l.val≤L n k.val m l.val+alpha*(D a n k.val*W c m l.val+W a n k.val*D c m l.val):=by
    have aon:=wz a n hn k;have con:=wz c m hm l
    have high (h:10<n ∨ 10<m):H n k.val m l.val≤alpha*(W a n k.val*W c m l.val):=by
      have hh:11≤n+m:=by omega
      have r49:49/100≤z.re:=by change 49/100≤r/2;linarith
      have hhR:(11:ℝ)≤n+m:=by exact_mod_cast hh
      have rate:5≤(ritzRate z n k.val).re+(ritzRate z m l.val).re:=by
        rw [ritz_bin_rate_real _ (Nat.le_of_lt_succ k.isLt),ritz_bin_rate_real _ (Nat.le_of_lt_succ l.isLt),←add_mul]
        have eq:=(mul_le_mul hhR r49 (by norm_num : (0:ℝ)≤49/100) (by positivity : 0≤(n:ℝ)+m))
        linarith
      exact (le_abs_self _).trans ((pair_major _ _ _ _ j rate).trans (mul_le_mul_of_nonneg_left (mul_le_mul (maj a n hn k) (maj c m hm l) (norm_nonneg _) aon) alpha0))
    by_cases sn:n<11
    · by_cases sm:m<11
      · simp only [L,sn,sm,ite_true,D,show ¬10<n by omega,show ¬10<m by omega,ite_false,zero_mul,mul_zero,add_zero] 
        by_cases nz:n=0
        · subst n;have hk:k.val=0:=by omega
          simp [H,A,col_zero,lowPair,pairMoment]
        by_cases mz:m=0
        · subst m;have hl:l.val=0:=by omega
          simp [H,C,col_zero,lowPair,pairMoment]
        have lo (i:ℕ) (hi:i≤n+m):0<(ritzMode (n+m) i).lower :=
          low_denom ⟨n+m,by omega⟩ (by dsimp;omega) ⟨i,by dsimp;omega⟩
        have K:=pairBox_holds ep small rl ru rt (box_holds ep small rl ru rt hp a n (by omega) k)
          (box_holds ep small rl ru rt hp c m (by omega) l) n k.val m l.val j (by omega) (by omega) (lo _ (by omega)) (lo _ (by omega))
        let B:=pairBox (box a n k.val) (box c m l.val) n k.val m l.val j
        change |P*H n k.val m l.val-B.mid|≤(B.rad:ℝ) at K
        change H n k.val m l.val≤(lowPair a c j n k.val m l.val:ℝ)/P
        apply (le_div_iff₀ p0).mpr
        have E:lowPair a c j n k.val m l.val=B.mid+B.rad:=by simp [lowPair,nz,mz,B]
        rw [E,Int.cast_add];linarith only [(abs_le.mp K).2]
      · simp only [L,sn,sm,ite_true,ite_false,D,show ¬10<n by omega,show 10<m by omega,zero_mul,zero_add]
        exact high (Or.inr (by omega))
    · have h:=high (Or.inl (by omega))
      have c0:0≤D c m l.val:=by dsimp only [D];split_ifs <;> positivity
      simp only [L,sn,ite_false,D,show 10<n by omega,ite_true,zero_add] at *
      exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg aon c0)) alpha0)
  have MX (a:Col):tri 33 (W a)=(allMass a:ℝ)/P:=by
    dsimp only [W];simp only [div_eq_mul_inv,tri_rmul,tri_nat,allMass]
  have DX (a:Col):tri 33 (D a)=(highMass a:ℝ)/P:=by
    have E (n k:ℕ):D a n k=((if 10<n then weight a n k else 0:ℤ):ℝ)*P⁻¹:=by dsimp [D,W];split_ifs <;> simp [div_eq_mul_inv]
    change tri 33 (fun n k=>D a n k)=_
    simp_rw [E];rw [tri_rmul,tri_nat];rfl
  have LX: tri 33 (fun n k=>tri 33 (fun m l=>L n k m l))=(lowPrice a c j:ℝ)/P:=by
    have E (n k:ℕ): tri 33 (fun m l=>L n k m l) = if n<11 then (part a c j n k:ℝ)*P⁻¹ else 0:=by
      by_cases h:n<11
      · simp only [L,h,ite_true,tri_low,div_eq_mul_inv,tri_rmul,tri_nat,part]
      · simp [L,h,tri]
    simp_rw [E];rw [tri_low,tri_rmul,tri_nat];rfl
  change tri 33 (fun n k=>tri 33 (fun m l=>H n k m l))≤_
  let R:=fun n k m l=>L n k m l+alpha*(D a n k*W c m l+W a n k*D c m l)
  have rows (n:ℕ) (hn:n<33) (k:Fin (n+1)):tri 33 (fun m l=>H n k.val m l)≤tri 33 (fun m l=>R n k.val m l):=tri_mono _ _ (fun m hm l=>both n hn k m hm l)
  have fieldBound:=tri_mono (N:=33) (fun n k=>tri 33 (fun m l=>H n k m l)) (fun n k=>tri 33 (fun m l=>R n k m l)) rows
  apply fieldBound.trans;dsimp only [R]
  simp only [tri_add,tri_lmul,tri_rmul,LX,DX,MX]
  dsimp only [fee,P,alpha];push_cast;apply le_of_eq;ring
end KS.Stability.RitzGram
