import KS.Stability.FiniteIntervals.HLContactFootRestart
import KS.Stability.FiniteIntervals.HLContactFootSupport
import KS.Stability.Estimates.StoppedAmplitude
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability

theorem finite_HL_foot_small_past (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ)
    {t X p V D : ℝ} (hV : 1≤V) (box : HLFootBox φ hφ t X p V D) :
    ProtectedActualFootPast φ hφ p t X V := by
  let r:=V^(-(1/3:ℝ))
  have hr : V^(-1/3:ℝ)=r := by dsimp only [r];congr 1;norm_num
  have H := joint_wall_true_moving_foot_past φ hφ t t p t X 0 V hV
  dsimp only at H
  rw [hr] at H
  obtain ⟨pos,cap⟩ := box
  have w : 0≤5*V^D*V := by have vp:=zero_lt_one.trans_le hV;positivity
  have a : 0≤V^D := Real.rpow_nonneg (zero_le_one.trans hV) _
  apply H (by linarith only [pos,a]) _ t ⟨le_rfl,le_rfl⟩ X
  · simp
  · intro s hs x hx
    apply cap s ⟨by linarith only [a,hs.1],hs.2⟩ x
    linarith only [hx,w]

theorem finite_HL_contact_foot_stop {κ D : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤D) (budget : 4+κ<D*(κ/2000)) :
    ∃ m : ℝ,1<m ∧ ∀ (φ : H1) (hφ : star (h1ToL2 φ)=h1ToL2 φ) (t X p V : ℝ),1≤V →
    HLFootBox φ hφ t X p V D →
    HLFootSupport (physicalKSHeight φ hφ t) X (V^D) (5*V^D*V) →
    ∃ w B : ℝ,B≤m ∧ ProtectedActualFootPast φ hφ w t X B := by
  obtain ⟨cut,step⟩ := Filter.eventually_atTop.1 (finite_HL_foot_restart hk hk₁ D1 budget)
  let m:=max 2 cut
  have hm : 1<m := (by norm_num : (1:ℝ)<2).trans_le (le_max_left ..)
  refine ⟨m,hm,?_⟩
  intro φ hφ t X p V0 hV start support
  let A:=scaleAmplitude V0 (κ/2000)
  obtain ⟨N,stop,active⟩ := scaleAmplitude_first_stop (g:=κ/2000) hV hm ⟨by linarith,by linarith⟩
  have descend : ∀ i≤N,∃ w,HLFootBox φ hφ t X w (A i) D ∧
      HLFootSupport (physicalKSHeight φ hφ t) X ((A i)^D) (5*(A i)^D*(A i)) := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa only [A,scaleAmplitude_zero] using Exists.intro p (And.intro start support)
    | succ i ih =>
      intro bound
      let V:=A i
      let v:=V^(1-κ/2000)
      let h:=V^D
      let w:=5*h*V
      let r:=V^(-(1/3:ℝ))
      have activeV : m≤V := active i (by omega)
      obtain ⟨w₀,box,supp⟩ := ih (by omega)
      obtain ⟨V1,v1,age,charge,H⟩ := step V ((le_max_right ..).trans activeV)
      have Vp:=zero_lt_one.trans_le V1
      have hp : 0<h := Real.rpow_pos_of_pos Vp _
      have wp : 0<w := by dsimp only [w];positivity
      have old := finite_HL_foot_support_centered φ hφ w₀ t X h w wp.le supp
      have inner : X∈Ioo (X-w+4*h*V) (X+w-4*h*V) := by
        dsimp only [w];constructor <;> nlinarith only [mul_pos hp Vp]
      obtain ⟨pos,cap⟩ := box
      obtain ⟨q,_,next⟩ := H φ hφ w₀ t t (X-w) (X+w) X pos inner (by
        intro s hs y hy
        apply cap s hs _
        apply abs_le.mpr
        exact ⟨by linarith only [hy.1],by linarith only [hy.2]⟩) old
      have shrunk := finite_HL_foot_support_shrink supp (Real.rpow_pos_of_pos (zero_lt_one.trans_le v1) D)
        age (charge.trans (by change 4*h*V≤5*h*V;nlinarith only [mul_pos hp Vp]))
      have succAmp : A (i+1)=v := scaleAmplitude_succ V0 (κ/2000) i hV
      rw [succAmp]
      exact ⟨w₀+q,by simpa only [sub_self,mul_zero,add_zero] using next,shrunk⟩
  obtain ⟨w,box,_⟩ := descend N le_rfl
  have a1 : 1≤A N := Real.one_le_rpow hV (pow_nonneg (show 0≤1-κ/2000 by linarith) N)
  exact ⟨w,A N,stop.le,finite_HL_foot_small_past φ hφ a1 box⟩
end KS.Stability
