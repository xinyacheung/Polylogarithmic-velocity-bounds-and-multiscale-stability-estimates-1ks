import KS.Stability.Ritz.CellComplement
open Set MeasureTheory
namespace KS.Stability
/-- Uniform cell complement: the same global primitive vanishes at every
grid point and costs h/2 on the whole finite interval. -/
theorem shock_ritz_projector_mesh (g : ℝ→ℝ) (N : ℕ) {h : ℝ} (hp : 0<h)
    (i1 : IntervalIntegrable g volume 0 (N*h))
    (i2 : IntervalIntegrable (fun s=>(g s)^2) volume 0 (N*h))
    (cancel : ∀ i<N,(∫ s in (i:ℝ)*h..((i:ℝ)+1)*h,g s)=0) :
    let G:=fun x=>∫ s in (0:ℝ)..x,g s
    (∀ i≤N,G ((i:ℝ)*h)=0) ∧
    (∫ x in (0:ℝ)..(N*h),(G x)^2)≤(h/2)^2*(∫ x in (0:ℝ)..(N*h),(g x)^2) := by
  intro G
  let L:=(N:ℝ)*h
  have lp : 0≤L:=by dsimp only [L];positivity
  have ix {a b : ℝ} (ap : 0≤a) (ab : a≤b) (bl : b≤L) : uIcc a b⊆uIcc 0 L:=by
    rw [uIcc_of_le ab,uIcc_of_le lp];exact Icc_subset_Icc ap bl
  have ends (i : ℕ) (hin : i<N) :
      0≤(i:ℝ)*h ∧ (i:ℝ)*h≤((i:ℝ)+1)*h ∧ ((i:ℝ)+1)*h≤L:=by
    refine ⟨by positivity,by linarith,?_⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hin) hp.le
  have base (i : ℕ) (hin : i≤N) : G ((i:ℝ)*h)=0:=by
    induction i with
    | zero=>simp [G]
    | succ i ih=>
      have hN:=Nat.lt_of_succ_le hin
      obtain ⟨ap,ab,bl⟩:=ends i hN
      have add:=intervalIntegral.integral_add_adjacent_intervals (i1.mono_set (ix le_rfl ap (ab.trans bl))) (i1.mono_set (ix ap ab bl))
      change (∫ s in (0:ℝ)..((i.succ:ℝ)*h),g s)=0
      rw [Nat.cast_succ,←add];change G ((i:ℝ)*h)+_=0;rw [ih hN.le,cancel i hN,add_zero]
  have cG : ContinuousOn G (uIcc 0 L):=intervalIntegral.continuousOn_primitive_interval' i1 left_mem_uIcc
  have ig : IntervalIntegrable (fun x=>(G x)^2) volume 0 L:=(cG.pow 2).intervalIntegrable
  refine ⟨base,?_⟩
  suffices all : ∀ i≤N,(∫ x in (0:ℝ)..((i:ℝ)*h),(G x)^2)≤(h/2)^2*(∫ x in (0:ℝ)..((i:ℝ)*h),(g x)^2) from all N le_rfl
  intro i hi
  induction i with
  | zero=>simp
  | succ i ih=>
    have hN:=Nat.lt_of_succ_le hi
    obtain ⟨ap,ab,bl⟩:=ends i hN
    have cur:=shock_ritz_projector_primitive g ab (i1.mono_set (ix ap ab bl)) (i2.mono_set (ix ap ab bl)) (cancel i hN)
    have eq (x) (hx : x∈Icc ((i:ℝ)*h) (((i:ℝ)+1)*h)) : G x=∫ s in (i:ℝ)*h..x,g s:=by
      have add:=intervalIntegral.integral_add_adjacent_intervals (i1.mono_set (ix le_rfl ap (ab.trans bl))) (i1.mono_set (ix ap hx.1 (hx.2.trans bl)))
      have H:=base i hN.le
      change (∫ s in (0:ℝ)..x,g s)=_;change (∫ s in (0:ℝ)..((i:ℝ)*h),g s)=0 at H
      linarith only [add,H]
    have same : (∫ x in (i:ℝ)*h..(((i:ℝ)+1)*h),(G x)^2)=∫ x in (i:ℝ)*h..(((i:ℝ)+1)*h),(∫ s in (i:ℝ)*h..x,g s)^2:=by
      apply intervalIntegral.integral_congr;rw [uIcc_of_le ab];intro x hx;exact congrArg (fun z:ℝ=>z^2) (eq x hx)
    change _≤((((i:ℝ)+1)*h-(i:ℝ)*h)/2)^2*_ at cur
    rw [show ((i:ℝ)+1)*h-(i:ℝ)*h=h by ring,←same] at cur
    rw [Nat.cast_succ,←intervalIntegral.integral_add_adjacent_intervals (ig.mono_set (ix le_rfl ap (ab.trans bl))) (ig.mono_set (ix ap ab bl)),
      ←intervalIntegral.integral_add_adjacent_intervals (i2.mono_set (ix le_rfl ap (ab.trans bl))) (i2.mono_set (ix ap ab bl)),mul_add]
    exact add_le_add (ih hN.le) cur
end KS.Stability