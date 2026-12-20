import KS.Stability.Ritz.GridReadout
namespace KS.Stability.RitzReadoutMode
inductive Checked (modes : List RitzReadoutMode) (root : ℤ) :
    ℕ→List RitzCell→List RitzCell→List RitzPhase→List RitzPhase→Prop
  | nil (i : ℕ) (ps : List RitzPhase) : Checked modes root i [] [] ps ps
  | cons {i h g hs gs ps qs endPhase a} (computed : cell modes ps=some (qs,a))
      (priced : price i root a h g=true) (rest : Checked modes root (i+1) hs gs qs endPhase) :
      Checked modes root i (h::hs) (g::gs) ps endPhase
theorem checked_of_scan (modes : List RitzReadoutMode) (root : ℤ) (i : ℕ) (hs gs : List RitzCell)
    (ps endPhase : List RitzPhase) (verified : scan modes root i hs gs ps=some endPhase) :
    Checked modes root i hs gs ps endPhase := by
  induction hs generalizing i gs ps with
  | nil =>
    cases gs with
    | nil => simp only [scan,Option.some.injEq] at verified;subst endPhase;exact .nil i ps
    | cons => simp [scan] at verified
  | cons h hs ih =>
    cases gs with
    | nil => simp [scan] at verified
    | cons g gs =>
      cases E : cell modes ps with
      | none => simp [scan,E] at verified
      | some qr =>
        obtain ⟨qs,a⟩:=qr
        cases P : price i root a h g with
        | false => simp [scan,E,P] at verified
        | true => exact .cons E P (ih (i+1) gs qs (by simpa [scan,E,P] using verified))
theorem join_checked {m r i l t a b start mid stop} (left : Checked m r i l a start mid)
    (right : Checked m r (i+l.length) t b mid stop) : Checked m r i (l++t) (a++b) start stop := by
  induction left with
  | nil => simpa using right
  | cons e p rest ih =>
    apply Checked.cons e p
    apply ih
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using right


end KS.Stability.RitzReadoutMode
