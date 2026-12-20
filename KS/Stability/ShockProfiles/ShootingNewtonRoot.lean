import KS.Stability.ShockProfiles.ShootingJacobian
open Set Metric
namespace KS.Stability
/-- Uniform interval data for the exact shooting functions imply a zero
of both functions in the physical parameter box. -/
theorem shot_newton_box_root (f g : ℝ×ℝ→ℝ) (c : ℝ×ℝ) {R : ℝ} (rp : 0≤R)
    (fc : |f c|≤R/4) (gc : |g c|≤R/4)
    (cols : ∀ p∈closedBall c R,∀ axis : Bool,∃ v w : ℝ,
      HasDerivAt (fun t=>f (if axis then (t,p.2) else (p.1,t))) v (if axis then p.1 else p.2) ∧
      HasDerivAt (fun t=>g (if axis then (t,p.2) else (p.1,t))) w (if axis then p.1 else p.2) ∧
      |v-(if axis then 2.33 else 0.196)|≤0.051 ∧ |w-(if axis then -0.187 else 1.425)|≤0.051) :
    ∃ p∈closedBall c R,f p=0 ∧ g p=0 := by
  let F:=shotNewton f g
  have center : dist (F c) c≤R/2 := by
    change max |(c.1-(_-_))-c.1| |(c.2-(_+_))-c.2|≤_
    rw [max_le_iff,abs_le,abs_le];rw [abs_le] at fc gc
    constructor <;> constructor <;> linarith
  have mem (p : ℝ×ℝ) : p∈closedBall c R ↔
      p.1∈Icc (c.1-R) (c.1+R) ∧ p.2∈Icc (c.2-R) (c.2+R) := by
    change max |p.1-c.1| |p.2-c.2|≤R ↔ _
    simp only [max_le_iff,abs_le,mem_Icc];constructor <;> rintro ⟨⟨a,b⟩,⟨d,e⟩⟩ <;> exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have slope (p : ℝ×ℝ) (hp : p∈closedBall c R) (axis : Bool) :
      ∃ V : ℝ×ℝ,HasDerivAt (fun t=>F (if axis then (t,p.2) else (p.1,t))) V (if axis then p.1 else p.2) ∧ ‖V‖≤1/4 := by
    obtain ⟨v,w,df,dg,bv,bw⟩:=cols p hp axis
    refine ⟨_,?_,shot_newton_column axis bv bw⟩
    cases axis <;> simp only [Bool.false_eq_true,ite_true,ite_false] at *
    · exact ((hasDerivAt_const _ p.1).sub ((df.const_mul _).sub (dg.const_mul _))).prodMk
        ((hasDerivAt_id _).sub ((df.const_mul _).add (dg.const_mul _)))
    · exact ((hasDerivAt_id _).sub ((df.const_mul _).sub (dg.const_mul _))).prodMk
        ((hasDerivAt_const _ p.2).sub ((df.const_mul _).add (dg.const_mul _)))
  obtain ⟨p,hp,root⟩:=shot_fixed_point F c rp center (by
    rintro ⟨x,y⟩ hp ⟨u,v⟩ hq hv;change y=v at hv;subst v
    exact shot_quarter_axis (F:=fun t=>F (t,y)) ((mem _).mp hp).1 ((mem _).mp hq).1 (fun t ht =>
      slope (t,y) ((mem _).mpr ⟨ht,((mem _).mp hp).2⟩) true)) (by
    rintro ⟨x,y⟩ hp ⟨u,v⟩ hq hu;change x=u at hu;subst u
    exact shot_quarter_axis (F:=fun t=>F (x,t)) ((mem _).mp hp).2 ((mem _).mp hq).2 (fun t ht =>
      slope (x,t) ((mem _).mpr ⟨((mem _).mp hp).1,ht⟩) false))
  exact ⟨p,hp,shot_newton_root f g p root⟩

end KS.Stability