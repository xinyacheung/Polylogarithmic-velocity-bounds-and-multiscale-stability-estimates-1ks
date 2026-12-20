import KS.Stability.Ritz.ModeProducts
namespace KS.Stability.RitzMode
noncomputable def mass (l : List RitzMode) : ℝ := (l.map (fun v=>‖v.coeff‖)).sum
noncomputable def value (l : List RitzMode) (x : ℝ) (j : ℕ) : ℂ := (l.map (fun v=>v.eval x j)).sum
noncomputable def times (l r : List RitzMode) := l.flatMap (fun u=>r.map (fun v=>u.prod v))
theorem mass_times (l r : List RitzMode) : mass (times l r)=mass l*mass r := by
  have one (u : RitzMode) : mass (r.map (fun v=>u.prod v))=‖u.coeff‖*mass r := by
    induction r with
    | nil => simp [mass]
    | cons h t ih =>
      change ‖(u.prod h).coeff‖+mass (t.map (fun v=>u.prod v))=‖u.coeff‖*(‖h.coeff‖+mass t)
      rw [ih];simp [prod,mul_add]
  induction l with
  | nil => simp [times,mass]
  | cons h t ih =>
    change mass ((r.map (fun v=>h.prod v))++times t r)=(‖h.coeff‖+mass t)*mass r
    rw [show ∀ l s,mass (l++s)=mass l+mass s by intros;simp [mass],one,ih,add_mul]
theorem value_times (l r : List RitzMode) (x : ℝ) : value (times l r) x 0=value l x 0*value r x 0 := by
  have one (u : RitzMode) : value (r.map (fun v=>u.prod v)) x 0=u.eval x 0*value r x 0 := by
    induction r with
    | nil => simp [value]
    | cons h t ih =>
      change (u.prod h).eval x 0+value (t.map (fun v=>u.prod v)) x 0=u.eval x 0*(h.eval x 0+value t x 0)
      rw [eval_prod,ih,mul_add]
  induction l with
  | nil => simp [times,value]
  | cons h t ih =>
    change value ((r.map (fun v=>h.prod v))++times t r) x 0=(h.eval x 0+value t x 0)*value r x 0
    rw [show ∀ l s,value (l++s) x 0=value l x 0+value s x 0 by intros;simp [value],one,ih,add_mul]
theorem good_times {l r : List RitzMode} {n m : ℕ} {rate : ℝ}
    (a : ∀ u∈l,u.Good n rate) (b : ∀ v∈r,v.Good m rate) :
    ∀ z∈times l r,z.Good (n+m) rate := by
  intro z hz
  obtain ⟨u,hu,v,hv,rfl⟩ : ∃ u∈l,∃ v∈r,u.prod v=z := by simpa [times] using hz
  exact prod_good (a _ hu) (b _ hv)


end KS.Stability.RitzMode
