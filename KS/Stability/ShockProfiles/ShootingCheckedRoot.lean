import KS.Stability.ShockProfiles.ShootingIntegerDomain
import KS.Stability.ShockProfiles.ShootingIntegerNear
import KS.Stability.ShockProfiles.ShootingSharpTail
import KS.Stability.ShockProfiles.ShootingIntegerMass
open Complex Set Metric
namespace KS.Stability.ShotIntegerCertificate
open ShotIntBox
set_option maxHeartbeats 1500000 in
theorem shooting_root_of_checks {ε : ℝ} (ep : 0≤ε) (small : ε≤1/10^19)
    (checked : ∀ n<15,∀ k : Fin (n+2),rowCheck table e z n k.val=true)
    (closeV0 : near (finSum 15 fun n=>jet table z (arg 0) 0 n.val).re (1000000000000000000000000) 1000000000000=true)
    (closeV2 : near (finSum 15 fun n=>jet table z (arg 0) 2 n.val).re (0) 1000000000000=true)
    (closeDx0 : near (finSum 15 fun n=>diffJet table z (arg (10^18)) (dir true) 0 n.val).re (2330000000000000000000000) 50000000000000000000000=true)
    (closeDy0 : near (finSum 15 fun n=>diffJet table z (arg (10^18)) (dir false) 0 n.val).re (196000000000000000000000) 50000000000000000000000=true)
    (closeDx2 : near (finSum 15 fun n=>diffJet table z (arg (10^18)) (dir true) 2 n.val).re (-187000000000000000000000) 50000000000000000000000=true)
    (closeDy2 : near (finSum 15 fun n=>diffJet table z (arg (10^18)) (dir false) 2 n.val).re (1425000000000000000000000) 50000000000000000000000=true) :
    ∃ r : ℝ,99/100≤r ∧ r≤1 ∧ r^3+ε*r=1 ∧
    let u : ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    ∃ p∈closedBall centerP (1/10^10:ℝ),shotFull ε u 0 p=1 ∧ shotFull ε u 2 p=0 := by
  have sm : ε≤1/100 := small.trans (by norm_num)
  obtain ⟨r,rl,ru,rt,mass⟩:=shock_series_true_all_degrees ep sm
  refine ⟨r,rl,ru,rt,?_⟩
  intro u
  obtain ⟨he,hz⟩:=parameters ep small rl ru rt
  have ht:=holds_checked_table he hz table 15 checked
  have cap : ‖u‖≤1.01 := by
    have H:=Complex.sq_norm u
    change ‖u‖^2=r/2*(r/2)+(Real.sqrt (3*r^2+4*ε)/2)*(Real.sqrt (3*r^2+4*ε)/2) at H
    have K:=Real.sq_sqrt (show 0≤3*r^2+4*ε by positivity)
    nlinarith only [H,K,sm,mul_nonneg (sub_nonneg.mpr ru) (show 0≤1+r by linarith),norm_nonneg u]
  have rp : (0:ℝ)≤shotR := by norm_num [shotR]
  have narrow : 0≤(1/10^10:ℝ) := by norm_num
  have sub : closedBall centerP (1/10^10:ℝ)⊆closedBall centerP (shotR:ℝ) := Metric.closedBall_subset_closedBall (by norm_num [shotR])
  have gain:=certified_mass_gain ep sm rl rt ht mass
  have hc:=whole_arg (p:=centerP) (mem_closedBall_self rp)
  have V (j : ℕ) (hj : j=0 ∨ j=2) (m : ℤ)
      (check : near (finSum 15 fun n=>jet table z (arg 0) j n.val).re m (10^12)=true) :
      |shotFull ε u j centerP-(m:ℝ)/shotScale|≤21/10^12 := by
    have F:=finite_jet_near (N:=15) (j:=j) (m:=m) (tol:=10^12) ht hz center_arg check
    have tail:=shot_sharp_value_tail ε u _ j hj cap hc.2.le gain
    have H:=shot_sum_near (fun n=>shockSpatialLayer ε u (shotArg centerP) j n 0) 15 F tail.1 tail.2
    exact H.trans (by norm_num [shotScale])
  have J (p : ℝ×ℝ) (hp : p∈closedBall centerP (shotR:ℝ)) (axis : Bool) (j : ℕ) (hj : j=0 ∨ j=2)
      (m : ℤ) (check : near (finSum 15 fun n=>diffJet table z (arg (10^18)) (dir axis) j n.val).re m (5*10^22)=true) :
      |shotJac ε u j axis p-(m:ℝ)/shotScale|≤0.051 := by
    have hw:=whole_arg hp
    have F:=finite_diff_near (N:=15) (j:=j) (m:=m) (tol:=5*10^22) ht hz hw.1 (holds_dir axis) check
    have tail:=shot_diff_tail16 ε u _ _ j hj cap hw.2.le (show ‖shotDir axis‖≤1 by cases axis <;> simp [shotDir]) mass
    have H:=shot_sum_near (fun n=>shockShotDerivative ε u (shotArg p) (shotDir axis) j n) 15 F tail.1 tail.2
    exact H.trans (by norm_num [shotScale])
  apply shot_physical_root ε u cap mass centerP narrow (fun p hp=>(whole_arg (sub hp)).2)
  · have H:=V 0 (Or.inl rfl) _ closeV0
    norm_num [shotScale,shotR] at H ⊢;linarith
  · have H:=V 2 (Or.inr rfl) _ closeV2
    norm_num [shotScale,shotR] at H ⊢;linarith
  · intro p hp a
    cases a
    · constructor
      · have K:=J p (sub hp) false 0 (Or.inl rfl) _ closeDy0
        norm_num [shotScale] at K ⊢
        exact K
      · have K:=J p (sub hp) false 2 (Or.inr rfl) _ closeDy2
        norm_num [shotScale] at K ⊢
        exact K
    · constructor
      · have K:=J p (sub hp) true 0 (Or.inl rfl) _ closeDx0
        norm_num [shotScale] at K ⊢
        exact K
      · have K:=J p (sub hp) true 2 (Or.inr rfl) _ closeDx2
        norm_num [shotScale] at K ⊢
        exact K

end KS.Stability.ShotIntegerCertificate