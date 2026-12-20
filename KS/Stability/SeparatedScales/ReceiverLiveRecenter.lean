import KS.Stability.Flanks.JumpGateFrozen
open Set MeasureTheory
namespace KS.Stability

/-- Convert the original coarse Galilean label to the life in the same live
family at the actual laboratory point. The center and the width are fixed
for the whole cropped receiver. -/
theorem separated_scale_receiver_live_recenter {o c speed epoch t y x h T V Γ:ℝ}
    (center:c=o+speed*epoch) (vp:0≤V) (ht:h≤T)
    (strip:|x-(o+speed*t)|≤3*(4096*Γ*(V*T)))
    (hit:|y-(x-speed*(t-epoch))|≤h*V):
    |y-c|≤(12288*Γ+1)*(V*T) := by
  have eq:y-c=(y-(x-speed*(t-epoch)))+(x-(o+speed*t)):=by rw [center];ring
  rw [eq]
  calc _ ≤ _ := abs_add_le _ _
       _ ≤ h*V+3*(4096*Γ*(V*T)):=add_le_add hit strip
       _ ≤ T*V+3*(4096*Γ*(V*T)):=add_le_add (mul_le_mul_of_nonneg_right ht vp) le_rfl
       _ = _ := by ring

/-- Translate an original relative-time label with its original speed bound
to a fixed laboratory lifetime. The translated label is exactly the same Y. -/
theorem separated_scale_receiver_live_translate {Y:ℝ→ℝ} {a b s S T V:ℝ}
    (tp:0≤T) (l:T≤a) (lr:a≤b) (r:b≤S) (ac:AbsolutelyContinuousOnInterval Y 0 S)
    (travel:∀ u∈Icc 0 S,∀ v∈Icc 0 S,|Y u-Y v|≤V*|u-v|):
    ContinuousOn (fun t=>Y (t-s)) (Icc (s+a) (s+b)) ∧
    ∀ t∈Icc (s+a) (s+b),|Y (t-s)-Y ((s+a)-s)|≤V*(t-(s+a)) := by
  have sub(t:ℝ)(ht:t∈Icc (s+a) (s+b)):t-s∈Icc 0 S:=⟨by linarith only [ht.1,tp,l],by linarith only [ht.2,r]⟩
  have sz:0≤S:=tp.trans (l.trans (lr.trans r))
  have con:ContinuousOn Y (Icc 0 S):=by simpa only [uIcc_of_le sz] using ac.continuousOn
  refine ⟨con.comp (continuous_id.sub continuous_const).continuousOn sub,?_⟩
  intro t ht
  have le:0≤t-s-a:=by linarith only [ht.1]
  simpa only [add_sub_cancel_left,abs_of_nonneg le,sub_add_eq_sub_sub] using travel _ (sub t ht) a ⟨tp.trans l,lr.trans r⟩

end KS.Stability
