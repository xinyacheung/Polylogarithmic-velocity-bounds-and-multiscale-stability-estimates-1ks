import KS.Stability.ShockProfiles.ShootingIntegerJets
import KS.Stability.ShockProfiles.ShootingSumEnclosure
open Complex Finset
namespace KS.Stability.ShotIntBox
def near (a : ShotIntBall) (m tol : ℤ) := decide (abs (a.mid-m)+a.rad≤tol)
theorem holds_near {a : ShotIntBall} {x : ℝ} (ha : a.Holds x) {m tol : ℤ}
    (check : near a m tol=true) :
    |x-(m:ℝ)/shotScale|≤(tol:ℝ)/shotScale := by
  let P : ℝ := shotScale
  have Pp : 0<P := by norm_num [P,shotScale]
  have C : abs (a.mid-m)+a.rad≤tol := of_decide_eq_true check
  have Q : |(a.mid:ℝ)-m|+a.rad≤tol := by exact_mod_cast C
  have H:=abs_add_le (P*x-(a.mid:ℝ)) ((a.mid:ℝ)-m)
  rw [sub_add_sub_cancel] at H
  change |P*x-(a.mid:ℝ)|≤a.rad at ha
  change |x-(m:ℝ)/P|≤(tol:ℝ)/P
  apply (le_div_iff₀ Pp).mpr
  rw [←abs_of_pos Pp,←abs_mul,abs_of_pos Pp,sub_mul,div_mul_cancel₀ _ Pp.ne',mul_comm x P]
  linarith
theorem finite_jet_near {T : Table} {ε : ℝ} {z w : ShotIntBox} {u v : ℂ} {N j : ℕ}
    (ht : ∀ n<N,∀ k : Fin (n+2),(T n k.val).Holds (shockCoefficients ε u n k))
    (hz : z.Holds u) (hw : w.Holds v) {m tol : ℤ}
    (check : near (finSum N fun n=>jet T z w j n.val).re m tol=true) :
    |(∑ k : Fin N,shockSpatialLayer ε u v j k.val 0).re-(m:ℝ)/shotScale|≤(tol:ℝ)/shotScale :=
  holds_near (holds_finSum N _ _ (fun n=>holds_jet (ht n n.isLt) hz hw j)).1 check
theorem finite_diff_near {T : Table} {ε : ℝ} {z w d : ShotIntBox} {u v η : ℂ} {N j : ℕ}
    (ht : ∀ n<N,∀ k : Fin (n+2),(T n k.val).Holds (shockCoefficients ε u n k))
    (hz : z.Holds u) (hw : w.Holds v) (hd : d.Holds η) {m tol : ℤ}
    (check : near (finSum N fun n=>diffJet T z w d j n.val).re m tol=true) :
    |(∑ k : Fin N,shockShotDerivative ε u v η j k.val).re-(m:ℝ)/shotScale|≤(tol:ℝ)/shotScale :=
  holds_near (holds_finSum N _ _ (fun n=>holds_diffJet (ht n n.isLt) hz hw hd j)).1 check
end KS.Stability.ShotIntBox