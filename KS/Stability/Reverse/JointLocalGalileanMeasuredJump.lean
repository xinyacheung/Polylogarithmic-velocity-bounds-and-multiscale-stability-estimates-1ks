import KS.Stability.Reverse.JointLocalMeasuredMainFeet
import KS.Stability.Reverse.JointLocalLabValue
import KS.Stability.Estimates.EnvelopeWeakSpatial
open Set SchwartzMap
namespace KS.Stability

/-- Two genuine Galilean slices read by the measured shock amplitude in
the lab at its physical, drifted centre. Every finite box is translated
by that same final drift. -/
theorem reverse_joint_local_galilean_measured_jump :
    ∃ B≥(0:ℝ),∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
      {p epoch s T z c H r h M K a b d E v w : ℝ},
    0<s+T → a≤b → 0<h → 0<T → 0<M → 0<d → 0≤E → 0≤K → h*M<c → ∀ (rp : 0<r), c≤r → 2*r≤H →
    let F := physicalKSGalileanHeight φ hφ p epoch
    let shift := p*(s+T-epoch)
    let Z := z+shift
    let G := fun x => physicalKSHeight φ hφ (s+T) x-p*x
    let D := M*h*K
    let fee := (c+h*M)/(h+T)+4*E/d+2*d/h
    (∀ y∈Icc a b,∀ z∈Icc a b,|F s y-F s z|≤M*|y-z|) →
    (∀ y∈Icc a b,∀ z∈Icc a b,|F (s+T) y-F (s+T) z|≤M*|y-z|) →
    Icc (z-H) (z+H)⊆Ioo (a+4*h*M) (b-4*h*M) →
    (∀ x∈Icc (z-c-h*M) (z+c+h*M),
      |finiteProtectedHLValue (F (s+T)) a b h x-finiteProtectedHLValue (F s) a b (h+T) x|≤E) →
    v∈Icc (a+shift) (b+shift) → w∈Icc (a+shift) (b+shift) →
    (∀ q∈Icc (a+shift) (b+shift),shallowForesightAction G h Z v≤shallowForesightAction G h Z q) →
    (∀ q∈Icc (a+shift) (b+shift),shallowForesightAction G h Z w≤shallowForesightAction G h Z q) →
    (∀ q∈({(Z+c,Z+H),(Z-H,Z-c)} : Set (ℝ×ℝ)),
      ∀ x∈Icc (q.1-h*M) (q.2+h*M),∀ y∈Icc (q.1-h*M) (q.2+h*M),
      ∀ v∈Icc (a+shift) (b+shift),∀ w∈Icc (a+shift) (b+shift),
      (∀ f∈Icc (a+shift) (b+shift),shallowForesightAction G h x v≤shallowForesightAction G h x f) →
      (∀ f∈Icc (a+shift) (b+shift),shallowForesightAction G h y w≤shallowForesightAction G h y f) →
      |(x-v)/h-(y-w)/h|≤K) →
    ((Z-v)/h-(Z-w)/h)/2-fee-(K+D*(B/r))≤physicalTwoFlankHalfJump φ hφ r rp (s+T) Z := by
  obtain ⟨B,hB,paid⟩ := reverse_joint_local_measured_main_feet
  refine ⟨B,hB,?_⟩
  intro φ hφ p epoch s T z c H r h M K a b d E v w st ab hp Tp mp dp Ep Kp gap rp cr rH F shift Z G D fee birth terminal room close vi wi vm wm os
  let C := -(p^2*(s+T-epoch)/2)
  let G₀ := fun x => F s (x-shift)+C
  have inside {x : ℝ} (hx : x∈Icc (a+shift) (b+shift)) : x-shift∈Icc a b := by
    constructor <;> linarith only [hx.1,hx.2]
  have gl (x : ℝ) : G x=F (s+T) (x-shift)+C := by dsimp only [G,F,physicalKSGalileanHeight,shift,C]; rw [sub_add_cancel]; ring
  have lip (x : ℝ) (hx : x∈Icc (a+shift) (b+shift)) (y : ℝ) (hy : y∈Icc (a+shift) (b+shift)) :
      |G x-G y|≤M*|x-y| := by
    rw [gl x,gl y,add_sub_add_right_eq_sub]
    simpa only [sub_sub_sub_cancel_right] using terminal _ (inside hx) _ (inside hy)
  have old : LipschitzOnWith ⟨M,mp.le⟩ G₀ (Icc (a+shift) (b+shift)) := by
    apply LipschitzOnWith.of_dist_le_mul; intro x hx y hy
    change |(F s (x-shift)+C)-(F s (y-shift)+C)|≤M*|x-y|
    rw [add_sub_add_right_eq_sub]
    simpa only [sub_sub_sub_cancel_right] using birth _ (inside hx) _ (inside hy)
  have cp := (mul_pos hp mp).le.trans gap.le
  have cH : c≤H := by linarith only [cr,rH,rp]
  have left := (room (show z-H∈Icc (z-H) (z+H) from ⟨le_rfl,by linarith only [cp,cH]⟩)).1
  have right := (room (show z+H∈Icc (z-H) (z+H) from ⟨by linarith only [cp,cH],le_rfl⟩)).2
  obtain ⟨J,lipU⟩ := physicalKSHeightSlope_lipschitz φ hφ st
  apply paid φ hφ G₀ st (show a+shift≤b+shift by linarith only [ab]) hp Tp mp dp Ep Kp gap rp cr rH old.continuousOn lip
    (fun x _ y _ => lipU.dist_le_mul x y) ?_ ?_ vi wi vm wm os
  · intro x hx
    dsimp only [Z] at hx
    constructor <;> linarith only [hx.1,hx.2,left,right]
  · intro x hx
    dsimp only [Z] at hx
    have base : x-shift∈Icc (z-c-h*M) (z+c+h*M) := by constructor <;> linarith only [hx.1,hx.2]
    have ix : x-shift∈Icc a b := by constructor <;> nlinarith only [base.1,base.2,left,right,cH,mul_nonneg hp.le mp.le]
    simpa only [shift,sub_add_cancel] using reverse_joint_local_lab_comparison φ hφ p epoch s T a b h (x-shift) M E hp Tp mp.le ix birth terminal (close _ base)

end KS.Stability

