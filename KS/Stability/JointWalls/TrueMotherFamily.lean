import KS.Stability.JointWalls.ActiveBranches
import KS.Stability.JointWalls.ProtectedNativePair
import KS.Stability.JointWalls.ActiveMarkedMesh
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- A genuine stopped mother produces all its physical clamped children,
their near-block pairs, and one norm-preserving time mesh containing every
prescribed child-window cut. The terminal witness and child are shared by
all near sources feeding that receiver. -/
theorem joint_wall_true_mother_family {κ d α : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤d) (budget : 4+κ<d*(κ/2000)) (Γ : ℝ) (hg : 0≤Γ) :
    ∃ ct cx cut₀ : ℝ,0<ct ∧ 0<cx ∧ 2064*ct≤cx ∧ 16*Γ*ct≤cx ∧ 1≤cut₀ ∧
    ∀ V,cut₀≤V → ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} (p : HLProtectedReceiver φ hφ V d α)
    (b base : ℝ) (L D : ℝ → ℝ),
    let j:=p.layer
    let T:=ct*j.age*V^(-κ)
    let W:=cx*j.age*V^(1-κ)
    let ℓ:=W/4
    let a:=b-T
    let k:=(2*V)^(1/3:ℝ)
    let grid:=fun s=>motherGridIndices (L s) (D s) (base+j.speed*s) ℓ
    let G:=fun i : ℤ=>base+(i:ℝ)*ℓ+ℓ/2+j.speed*b
    0<a → Icc a b⊆Icc p.start p.finish →
    WallCover L (fun s=>L s+D s) a b → Convex ℝ (jointWallInteriorOn a b L (fun s=>L s+D s)) →
    (∀ s∈Icc a b,0<D s) → (∀ s∈Icc a b,∀ x∈Icc (L s) (L s+D s), |x-p.center s|≤3*p.width) →
    ∀ {z : ℕ} (coarse : Fin (z+1) → ℝ), Monotone coarse → coarse 0=a → coarse (Fin.last z)=b →
    ∃ (m : ℕ) (I : Fin m → ℤ) (u : Fin m → ℝ) (left width : Fin (m+1) → ℝ → ℝ)
      (n : ℕ) (t : Fin (n+1) → ℝ) (span : Fin n → ℝ≥0) (cut : Fin (z+1) → Fin (n+1)) (der : ℝ)
      (U : (c : Fin (m+1)) → (i : Fin n) → CanonicalWallCell φ hφ (t i.castSucc) (span i) der),
      Function.Injective I ∧ left 0=L ∧ width 0=D ∧ t 0=a ∧ t (Fin.last n)=b ∧ Monotone t ∧
      cut 0=0 ∧ Monotone cut ∧ (∀ i,t (cut i)=coarse i) ∧ (∀ i,t i.castSucc+(span i).val=t i.succ) ∧
      (∀ c s,s∈Icc a b → 0<width c s) ∧
      (∀ c,WallCover (left c) (fun s=>left c s+width c s) a b ∧
        Convex ℝ (jointWallInteriorOn a b (left c) (fun s=>left c s+width c s))) ∧
      (∀ c i,|(U c i).v| * (span i).val≤1 ∧ |(U c i).v+(U c i).e| * (span i).val≤1 ∧
        ∀ r∈Icc (0:ℝ) (span i).val,left c (t i.castSucc+r)=(U c i).l+(U c i).v*r ∧
          width c (t i.castSucc+r)=(U c i).d+(U c i).e*r) ∧
      1≤k ∧ k^3=2*V ∧ Γ*k^4*T+Real.log 2≤k*ℓ ∧ 8*Γ*k^4*T≤k*W ∧
      (∀ c,|u c-j.speed|≤V ∧ JointWallChosenChild p b (G (I c)) T W κ (u c) ∧
        ∃ Q : StoppedGridPair φ hφ left width 0 a b base j.speed ℓ k (I c),
          Q.child=c.succ ∧ Q.u=u c ∧ Q.W=W) ∧ ∀ i∈grid b,∀ k∈grid a,(i-k).natAbs≤1 → ∃! c,I c=i := by
  obtain ⟨ct,cx,cut₀,tp,xp,tiny,ratio,cut1,classify⟩:=joint_wall_active_branches (α:=α) hk hk₁ D1 budget Γ hg
  refine ⟨ct,cx,cut₀,tp,xp,tiny,ratio,cut1,?_⟩
  intro V high φ hφ p b base L D j T W ℓ a k grid G ap time cover convex wide inside z coarse co st en
  have v1:=cut1.trans high
  have vp:=zero_lt_one.trans_le v1
  have σ0:=Real.rpow_pos_of_pos vp (-κ)
  have Tpos : 0<T:=mul_pos (mul_pos tp j.hAge) σ0
  have wp : 0<W:=mul_pos (mul_pos xp j.hAge) (Real.rpow_pos_of_pos vp _)
  have lp : 0<ℓ:=div_pos wp (by norm_num)
  have ab : a≤b:=sub_le_self _ Tpos.le
  have bt : b∈Icc a b:=⟨ab,le_rfl⟩
  obtain ⟨kp,cube,size,far,near,m,I,Z,u,inj,pair,lookup⟩:=classify V high p b base L D (time bt) (wide _ bt)
    (fun x hx=>inside b bt x ⟨hx.1.le,hx.2.le⟩)
  have scale : 2064*V*T≤W:=by
    have H:=mul_le_mul_of_nonneg_right tiny (mul_pos (mul_pos j.hAge vp) σ0).le
    dsimp only [T,W];rw [sub_eq_add_neg,Real.rpow_add vp,Real.rpow_one];nlinarith only [H]
  have move (c) : |u c-j.speed| * (b-a)≤W/4:=by
    rw [show b-a=T by dsimp only [a];ring]
    nlinarith only [mul_le_mul_of_nonneg_right (pair c).2.2.2.1 Tpos.le,scale,mul_nonneg vp.le Tpos.le]
  let o:=fun c=>base+(I c:ℝ)*ℓ+ℓ/2+(j.speed-u c)*b
  let left : Fin (m+1) → ℝ → ℝ:=Fin.cases L (fun c s=>max (L s) (o c-3*W+u c*s))
  let right : Fin (m+1) → ℝ → ℝ:=Fin.cases (fun s=>L s+D s) (fun c s=>min (L s+D s) (o c+3*W+u c*s))
  let width:=fun c s=>right c s-left c s
  obtain ⟨positive,hull,der,n,t,span,cut,U,start,last,mon,c0,cm,cs,clock,charts⟩:=joint_wall_active_marked_mesh
    φ hφ L D a b base j.speed ℓ W u Z I coarse co st en 1 zero_lt_one ap ab lp wp (by dsimp only [ℓ];linarith)
    cover convex wide move (fun c=>(pair c).2.2.1) (fun c=>(pair c).2.1) (fun c=>(pair c).1)
  have L0 : left 0=L:=rfl
  have D0 : width 0=D:=by funext s;change L s+D s-L s=D s;ring
  have w (c) (s) (hs : s∈Icc a b) : 0<width c s:=sub_pos.mpr (positive c s hs)
  have shape (c : Fin (m+1)) : WallCover (left c) (fun s=>left c s+width c s) a b ∧
      Convex ℝ (jointWallInteriorOn a b (left c) (fun s=>left c s+width c s)):=by
    have endwall : (fun s=>left c s+width c s)=right c:=by funext s;dsimp only [width];ring
    rw [endwall];refine ⟨?_,hull c⟩
    induction c using Fin.cases with
    | zero => exact cover
    | succ i => exact insert_right_wall (insert_left_wall cover (o i-3*W) (u i)) (o i+3*W) (u i)
  refine ⟨m,I,u,left,width,n,t,span,cut,der,U,inj,L0,D0,start,last,mon,c0,cm,cs,clock,w,shape,charts,kp,cube,far,near,?_,lookup⟩
  intro c
  refine ⟨(pair c).2.2.2.1,(pair c).2.2.2.2,?_⟩
  apply joint_wall_protected_native_pair p v1 left width 0 c.succ b base (u c) κ ct cx k (I c)
    tp tiny kp cube (pair c).2.2.2.1 (by linarith only [size]) time (fun s hs=>⟨(w _ _ hs).le,(w _ _ hs).le⟩)
  · simpa only [L0,D0] using inside
  · intro s hs
    have endwall : left c.succ s+width c.succ s=right c.succ s:=by dsimp only [width];ring
    rw [L0,D0,endwall]
    change max _ (o c-3*W+u c*s)=max _ (G (I c)+u c*(s-b)-3*W) ∧
      min _ (o c+3*W+u c*s)=min _ (G (I c)+u c*(s-b)+3*W)
    dsimp only [o,G]
    constructor
    · congr 1;ring
    · congr 1;ring
end KS.Stability