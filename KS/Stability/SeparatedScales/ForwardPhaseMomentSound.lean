import KS.Stability.SeparatedScales.ForwardPhaseMoments
open Complex Metric
namespace KS.Stability.ForwardPhase
open ShotIntBox RitzGram
variable {p:ℝ×ℝ} (hp:p∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ))
include hp
private theorem point_holds {i:Mode} (vi:valid 6 i):
    (yb i).Holds (yy (shotArg p) i) ∧ (tb i).Holds (tt (shotArg p) i):=
  mode_boxes hp vi.1 vi.2.1 ⟨i.2,by have :=vi.2.2;omega⟩

private theorem lin_sound {i u:Mode} (vi:valid 6 i) (vu:valid 12 u) {h:ℕ} (hj:h≤1):
    (lin yb tb mb i u h).Holds (lin (yy (shotArg p)) (tt (shotArg p)) mm i u h):=by
  obtain ⟨yr,tr⟩:=point_holds hp vi
  obtain ⟨a,b,c⟩:=plus_valid vi vu
  have v:valid 20 (plusIdx i u):=⟨a,by omega,c⟩
  exact holds_add (holds_mul yr (moment_holds v (j:=h+1) (by omega))) (holds_mul tr (moment_holds v (j:=h) (by omega)))

theorem L_holds {u:Mode} (vu:valid 12 u) {h:ℕ} (hj:h≤1):
    (lb u h).Holds (LL (shotArg p) u h):=total_holds _ _ _ (fun _i hi=>lin_sound hp (mode_valid hi) vu hj)

theorem pair_holds {i j:Mode} (vi:valid 6 i) (vj:valid 6 j):
    (pair yb tb mb i j).Holds (pair (yy (shotArg p)) (tt (shotArg p)) mm i j):=by
  obtain ⟨y,t⟩:=point_holds hp vj
  have v:valid 12 j:=⟨vj.1,vj.2.1.trans (by decide),vj.2.2⟩
  exact holds_add (holds_mul y (lin_sound hp vi v (h:=1) le_rfl)) (holds_mul t (lin_sound hp vi v (h:=0) (by decide)))

theorem mixed_holds {j k:Mode} (vj:valid 6 j) (vk:valid 6 k):
    (mixed yb tb mb lb j k).Holds (mixed (yy (shotArg p)) (tt (shotArg p)) mm (LL (shotArg p)) j k):=by
  obtain ⟨yj,tj⟩:=point_holds hp vj
  obtain ⟨yk,tk⟩:=point_holds hp vk
  have v12:valid 12 (plusIdx j k):=plus_valid vj vk
  have v20:valid 20 (plusIdx j k):=⟨v12.1,v12.2.1.trans (by decide),v12.2.2⟩
  have u:=L_holds hp v12 (h:=0) (by decide)
  have v:=L_holds hp v12 (h:=1) (by decide)
  have m0:=holds_add (holds_mul yj v) (holds_mul tj u)
  have m1:=holds_mul yj u
  have d0:=moment_holds v20 (j:=0) (by decide)
  have d1:=moment_holds v20 (j:=1) (by decide)
  have d2:=moment_holds v20 (j:=2) (by decide)
  exact holds_add (holds_mul m0 (holds_add (holds_mul tk d0) (holds_mul yk d1)))
    (holds_mul m1 (holds_add (holds_mul tk d1) (holds_mul yk d2)))

omit hp
def cb6 :=total modes tb
def rb6 :=total modes (fun i=>total modes (pair yb tb mb i))
def kb6 :=(whole 2).mul (total modes (fun i=>total modes (fun j=>pair yb tb mb i j*mb (plusIdx i j) 0)))
def ib6 :=(whole 2).mul (total modes (fun j=>total modes (mixed yb tb mb lb j)))

include hp
theorem four_boxes :
    cb6.Holds (c6 (shotArg p)) ∧ rb6.Holds (row6 (shotArg p)) ∧ kb6.Holds (kernel6 (shotArg p)) ∧ ib6.Holds (inner6 (shotArg p)):=by
  refine ⟨total_holds _ _ _ (fun i h=>(point_holds hp (mode_valid h)).2),
    total_holds _ _ _ (fun i h=>total_holds _ _ _ (fun j hj=>pair_holds hp (mode_valid h) (mode_valid hj))),?_,?_⟩
  · apply holds_mul (show (whole 2).Holds (2:ℂ) by simpa using holds_whole 2)
    apply total_holds;intro i hi;apply total_holds;intro j hj
    have vi:=mode_valid hi
    have vj:=mode_valid hj
    have v:=plus_valid vi vj
    exact holds_mul (pair_holds hp vi vj) (moment_holds ⟨v.1,v.2.1.trans (by decide),v.2.2⟩ (j:=0) (by decide))
  · apply holds_mul (show (whole 2).Holds (2:ℂ) by simpa using holds_whole 2)
    exact total_holds _ _ _ (fun i hi=>total_holds _ _ _ (fun j hj=>mixed_holds hp (mode_valid hi) (mode_valid hj)))
end KS.Stability.ForwardPhase
