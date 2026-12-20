import KS.Stability.JointWalls.MarkedMovementMesh
import KS.Stability.JointWalls.CanonicalCell
open Set Filter MeasureTheory
open scoped NNReal ContDiff Topology InnerProduct
namespace KS.Stability
variable {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ}
/-- Install one datum-independent canonical propagator per actual layer
and common time cell. The same clock limits both absolute laboratory wall displacements. -/
theorem joint_wall_marked_movement_cells {m z : ℕ} (L R : Fin m → ℝ → ℝ) (M : Fin m → ℝ)
    {a b ρ : ℝ} (coarse : Fin (z+1) → ℝ) (co : Monotone coarse) (c0 : coarse 0=a) (ce : coarse (Fin.last z)=b) (radius : 0<ρ) (ha : 0<a) (_hab : a≤b) (covers : ∀ j,WallCover (L j) (R j) a b)
    (wide : ∀ j t,t∈Icc a b → L j t<R j t)
    (cap : ∀ j t,t∈Icc a b → ∀ x∈Icc (L j t) (R j t),deriv (physicalKSHeightSlope φ hφ t) x≤M j) :
    ∃ (n : ℕ) (time : Fin (n+1) → ℝ) (T : Fin n → ℝ≥0) (cut : Fin (z+1) → Fin (n+1))
        (U : (j : Fin m) → (i : Fin n) → CanonicalWallCell φ hφ (time i.castSucc) (T i) (M j)),
      time 0=a ∧ time (Fin.last n)=b ∧ Monotone time ∧ cut 0=0 ∧ Monotone cut ∧ (∀ i,time (cut i)=coarse i) ∧
      (∀ i,time i.castSucc+(T i).val=time i.succ) ∧
      ∀ j i,|(U j i).v| * (T i).val≤ρ ∧ |(U j i).v+(U j i).e| * (T i).val≤ρ ∧ ∀ r,r∈Icc 0 (T i).val →
        L j (time i.castSucc+r)=(U j i).l+(U j i).v*r ∧
        R j (time i.castSucc+r)-L j (time i.castSucc+r)=(U j i).d+(U j i).e*r := by
  obtain ⟨n,t,cut,t0,tT,ord,first,cm,cs,edges⟩ := joint_wall_marked_movement_mesh L R coarse co radius (by simpa only [c0,ce] using covers)
  rw [c0] at t0
  rw [ce] at tT
  let s := fun i : Fin n => t i.castSucc
  let T := fun i : Fin n => (⟨t i.succ-s i,sub_nonneg.mpr (ord (Fin.castSucc_le_succ i))⟩ : ℝ≥0)
  have interval (i : Fin n) (r : ℝ) (hr : r∈Icc 0 (T i).val) : s i+r∈Icc (s i) (t i.succ) := by
    change 0≤r ∧ r≤t i.succ-s i at hr
    exact ⟨by linarith only [hr.1],by linarith only [hr.2]⟩
  have inside (i : Fin n) (r : ℝ) (hr : r∈Icc 0 (T i).val) : s i+r∈Icc a b := by
    rw [←t0,←tT]
    exact ⟨(ord (Fin.zero_le _)).trans (interval i r hr).1,(interval i r hr).2.trans (ord (Fin.le_last _))⟩
  have pos (i : Fin n) : 0<s i := ha.trans_le (t0 ▸ ord (Fin.zero_le i.castSucc))
  have solve (j : Fin m) (i : Fin n) : ∃ U : CanonicalWallCell φ hφ (s i) (T i) (M j),
      |U.v| * (T i).val≤ρ ∧ |U.v+U.e| * (T i).val≤ρ ∧ ∀ r∈Icc 0 (T i).val,L j (s i+r)=U.l+U.v*r ∧ R j (s i+r)-L j (s i+r)=U.d+U.e*r := by
    obtain ⟨p,v,q,e,lv,rv,h⟩ := edges j i
    let l := p+v*s i
    let d := q+e*s i-l
    have chart (r : ℝ) (hr : r∈Icc 0 (T i).val) :
        L j (s i+r)=l+v*r ∧ R j (s i+r)-L j (s i+r)=d+(e-v)*r := by
      obtain ⟨hL,hR⟩ := h _ (interval i r hr)
      rw [hL,hR]
      dsimp only [l,d]; constructor <;> ring
    have w (r : TimeInterval (T i)) : 0<affineWall (T i) d (e-v) r := by
      change 0<d+(e-v)*r.val
      rw [←(chart _ r.property).2]
      exact sub_pos.mpr (wide j _ (inside i _ r.property))
    obtain ⟨U,hl,hd,hv,he⟩ := joint_wall_canonical_cell φ hφ (s i) (T i) l d v (e-v) (M j) (pos i) w (by
      intro r y hy
      change deriv (physicalKSHeightSlope φ hφ (s i+r.val)) ((l+v*r.val)+(d+(e-v)*r.val)*y)≤M j
      rw [←(chart _ r.property).1,←(chart _ r.property).2]
      apply cap j _ (inside i _ r.property)
      have H := wide j _ (inside i _ r.property)
      exact ⟨by nlinarith only [mul_nonneg (sub_nonneg.mpr H.le) hy.1],
        by nlinarith only [mul_nonneg (sub_nonneg.mpr H.le) (sub_nonneg.mpr hy.2)]⟩)
    refine ⟨U,by simpa only [hv] using lv,?_,by simpa only [hl,hd,hv,he] using chart⟩
    rw [hv,he,show v+(e-v)=e by ring]
    exact rv
  choose U hU using solve
  exact ⟨n,t,T,cut,U,t0,tT,ord,first,cm,cs,fun i => by change s i+(t i.succ-s i)=_; ring,hU⟩
end KS.Stability
