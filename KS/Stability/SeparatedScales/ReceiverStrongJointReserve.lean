import KS.Stability.SeparatedScales.ReceiverStrongRate
namespace KS.Stability

/-- Uniform choices leave positive reserves after all strong ancestor cross terms. -/
theorem separated_scale_receiver_strong_joint_reserve {ν low D : ℝ}
    (np : 0<ν) (lp : 0<low) (gp : 0≤D) :
    let m:=min ν low
    let ε:=min (ν/(16*(D+1))) (m/112)
    let η:=m/32
    0<ε ∧ 0<η ∧ ∀ tail fit : ℝ,tail≤ν/8 → fit≤ν/8 →
      let n:=ν-tail-fit-2*ε*D
      ν/2≤n ∧ m/4≤min n low-2*η-14*ε := by
  intro m ε η
  have mp : 0<m:=lt_min np lp
  have xp : 0<ε:=lt_min (div_pos np (by positivity)) (by positivity)
  have ep : 0<η:=div_pos mp (by norm_num)
  refine ⟨xp,ep,?_⟩
  intro tail fit ht hf n
  have h : ε*(16*(D+1))≤ν:=(le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have ecap : ε≤m/112:=min_le_right _ _
  have bound : ν/2≤n:=by dsimp only [n];nlinarith only [ht,hf,h,xp,np]
  have mm : m/2≤min n low:=le_min (by linarith only [bound,min_le_left ν low]) (by linarith only [lp,min_le_right ν low])
  exact ⟨bound,by dsimp only [η];linarith only [mm,ecap,mp]⟩

end KS.Stability

