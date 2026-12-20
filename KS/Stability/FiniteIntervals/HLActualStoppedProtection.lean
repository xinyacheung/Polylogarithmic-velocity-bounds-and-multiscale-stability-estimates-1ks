import KS.Stability.FiniteIntervals.HLUniformAncestorFootSource
import KS.Stability.FiniteIntervals.HLReceiverPointData
import KS.Stability.JointWalls.InheritedCollar
import KS.Stability.JointWalls.StoppedProtectionData
open Set Filter MeasureTheory SchwartzMap
open scoped NNReal ContDiff Topology InnerProduct BigOperators
namespace KS.Stability
/-- Clipped common ancestry and a bounded displacement of each affine wall
on this time cell furnish the complete physical stopped protection record. -/
theorem finite_HL_actual_stopped_protection {κ D : ℝ} (hk : 0<κ) (hk₁ : κ≤1)
    (D1 : 1≤D) (budget : 4+κ<D*(κ/2000)) :
    ∃ E : ℝ,0≤E ∧ ∀ {φ : H1} {hφ : star (h1ToL2 φ)=h1ToL2 φ} {α : ℝ} {n : ℕ}
    (A : Fin (n+1) → ℝ) (p : (i : Fin (n+1)) → HLProtectedReceiver φ hφ (A i) D α)
    (s T l w v e obs k : ℝ), (∀ i,1≤A i) → 0<s → 0≤T →
    (∀ r∈Icc (0:ℝ) T,0<w+e*r) → |v| *T≤1 → |v+e| *T≤1 →
    (∀ i,(p i).start≤s ∧ s+T≤(p i).finish) →
    (∀ i r,r∈Icc (0:ℝ) T → ∀ x∈Icc (l+v*r) (l+v*r+(w+e*r)), |x-(p i).center (s+r)|≤3*(p i).width) →
    |(p (Fin.last n)).layer.speed-obs|≤A (Fin.last n) → k^3=2*A (Fin.last n) →
    JointWallStoppedProtection (fun i=>(p i).layer) (fun i=>(p i).protection)
      s T l w v e obs (A (Fin.last n)) k E := by
  obtain ⟨E,E0,source⟩ := finite_HL_uniform_ancestor_foot_source hk hk₁ D1 budget
  refine ⟨E,E0,?_⟩
  intro φ hφ α n A p s T l w v e obs k amp sp tp width left right times strip near cube
  have time (i : Fin (n+1)) (r : ℝ) (hr : r∈Icc (0:ℝ) T) : s+r∈Icc (p i).start (p i).finish :=
    ⟨by linarith only [(times i).1,hr.1],by linarith only [(times i).2,hr.2]⟩
  have point (i : Fin (n+1)) (r : ℝ) (hr : r∈Icc (0:ℝ) T) (x : ℝ) (hx : x∈Icc (l+v*r) (l+v*r+(w+e*r))) :=
    finite_HL_receiver_point_data (p i) (amp i) (time i r hr) (strip i r hr x hx)
  have size (i : Fin (n+1)) : 1≤(p i).layer.age ∧ 1≤((p i).layer.L:ℝ) := by
    rw [(p i).age,(p i).amplitude]
    exact ⟨Real.one_le_rpow (amp i) (zero_le_one.trans D1),amp i⟩
  have collar := joint_wall_inherited_collar (fun i=>(p i).layer) s T l w v e sp tp width left right size
    (by
      intro i t ht
      let r:=t-s
      have hr : r∈Icc (0:ℝ) T := ⟨sub_nonneg.mpr ht.1,by dsimp only [r];linarith only [ht.2]⟩
      have pt := (point i r hr (l+v*r) ⟨le_rfl,le_add_of_nonneg_right (width r hr).le⟩).1
      simpa only [r,add_sub_cancel] using pt)
    (by
      intro i r hr
      have ord := le_add_of_nonneg_right (a:=l+v*r) (width r hr).le
      exact ⟨(point i r hr _ ⟨le_rfl,ord⟩).2.1.1.le,(point i r hr _ ⟨ord,le_rfl⟩).2.1.2.le⟩)
  refine ⟨collar,?_,?_⟩
  · intro r hr y hy i
    let a:=T-r
    have ha : a∈Icc (0:ℝ) T := ⟨sub_nonneg.mpr hr.2.le,sub_le_self _ hr.1.le⟩
    have w0:=(width a ha).le
    have pt : l+v*a+(w+e*a)*y∈Icc (l+v*a) (l+v*a+(w+e*a)) :=
      ⟨le_add_of_nonneg_right (mul_nonneg w0 hy.1.le), by
        linarith only [show (w+e*a)*y≤w+e*a by simpa only [mul_one] using mul_le_mul_of_nonneg_left hy.2.le w0]⟩
    have ti : s+a∈Ioo (p i).start (p i).finish :=
      ⟨by dsimp only [a];linarith only [(times i).1,hr.2],by dsimp only [a];linarith only [(times i).2,hr.1]⟩
    have data := (p i).domain _ ti _ (strip i a ha _ pt)
    change (s+T-r,l+v*a+(w+e*a)*y)∈(p i).protection.domain 0 0
    simpa only [a,add_sub_assoc] using data
  · intro r hr x hx
    let a:=T-r
    have ha : a∈Icc (0:ℝ) T := ⟨sub_nonneg.mpr hr.2.le,sub_le_self _ hr.1.le⟩
    have xl : x∈Icc (l+v*a) (l+v*a+(w+e*a)) := ⟨hx.1.le,hx.2.le⟩
    have eqTime : s+T-r=s+a := by dsimp only [a];ring
    dsimp only
    rw [eqTime]
    let last:=Fin.last n
    have data:=point last a ha x xl
    refine ⟨⟨(p last).layer.speed,data.2.2.1⟩,?_,?_⟩
    · have triangle := abs_sub_le (physicalKSHeightSlope φ hφ (s+a) x) (p last).layer.speed obs
      linarith only [triangle,data.2.2.2,near,cube]
    · intro i
      have H := source (p i) (amp i) _ (time i a ha) _ (strip i a ha x xl)
      exact ⟨H _ (Set.mem_insert _ _),H _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
end KS.Stability
