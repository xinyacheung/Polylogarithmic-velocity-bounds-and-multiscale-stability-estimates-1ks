import KS.Stability.SeparatedScales.ReceiverLiveRecenter
import KS.Stability.Flanks.MacroMarkedPhysicalFit
open Set MeasureTheory SchwartzMap
namespace KS.Stability

/-- Locate a physical nonweak lattice point in its original funded life. The
given family can be the one selected using the very same coarse m and Y. -/
theorem separated_scale_receiver_live_hit {φ:H1} {hφ:star (h1ToL2 φ)=h1ToL2 φ}
    {V d α:ℝ} (p:HLProtectedReceiver φ hφ V d α)
    {t s T S h rad R Γ o:ℝ} {a b:ℝ} {I:Finset ℤ} {m:ℕ} (Y:ℤ→ℝ→ℝ)
    (F:Finset (ℤ×ℤ)) (J:{P // P∈F}→Finset ℕ) (l r:{P // P∈F}→ℕ→ℝ)
    (vp:0≤V) (hp:0≤h) (ht:h≤T) (_rp:0<rad) (qs:t-s∈Icc T S)
    (time:t∈Icc p.start p.finish) (room:∀ x∈Icc a b,|x-p.center t|≤3*p.width)
    (strip:∀ x∈Icc a b,|x-(o+p.layer.speed*t)|≤3*(4096*Γ*(V*T)))
    (cover:∀ q∈Icc T S,∀ i∈I,i%(m:ℤ)=0 →
      |Y i q-(o+p.layer.speed*p.layer.epoch)|≤(12288*Γ+1)*(V*T) →
      (∀ k∈I,k%(m:ℤ)=0 → Y k q=Y i q ∨ 4*rad≤|Y k q-Y i q|) →
      ∀ g,s+q∈Icc p.start p.finish → |g-p.center (s+q)|≤3*p.width →
      |Y i q-(g-p.layer.speed*(s+q-p.layer.epoch))|≤h*V →
      ∃ (P:{P // P∈F}) (n:ℕ),n∈J P ∧ q∈Icc (l P n) (r P n) ∧ Y (P.val.1*(m:ℤ)) q=Y i q)
    {v i:ℤ} {c δ:ℝ} (hi:i∈I) (modi:i%(m:ℤ)=0)
    (iso:∀ k∈I,k%(m:ℤ)=0 → Y k (t-s)=Y i (t-s) ∨ 4*rad+2*h*V< |Y k (t-s)-Y i (t-s)|)
    (hw:∃ x∈Icc a b,macroFlankLatticeHat R v x≠0 ∧ ¬receiverWeakFlankPoint φ hφ c δ V t x)
    (near:∀ x∈Icc a b,macroFlankLatticeHat R v x≠0 → ¬receiverWeakFlankPoint φ hφ c δ V t x →
      |Y i (t-s)-(x-p.layer.speed*(t-p.layer.epoch))|≤h*V):
    ∃ (P:{P // P∈F}) (n:ℕ),n∈J P ∧ t∈Icc (s+l P n) (s+r P n) ∧
      Y (P.val.1*(m:ℤ)) (t-s)=Y i (t-s) ∧ ∃ x∈Icc a b,macroFlankLatticeHat R v x≠0 ∧
        |x-(Y (P.val.1*(m:ℤ)) (t-s)+p.layer.speed*(t-p.layer.epoch))|≤h*V ∧ ¬receiverWeakFlankPoint φ hφ c δ V t x := by
  obtain ⟨x,hx,hχ,weak⟩:=hw
  have tight:=near x hx hχ weak
  have close:=separated_scale_receiver_live_recenter rfl vp ht (strip x hx) tight
  have sat:s+(t-s)=t:=by ring
  have sep (k:ℤ)(hk:k∈I)(modk:k%(m:ℤ)=0):Y k (t-s)=Y i (t-s) ∨ 4*rad≤|Y k (t-s)-Y i (t-s)|:=by
    rcases iso k hk modk with eq | dis
    · exact Or.inl eq
    · exact Or.inr (by nlinarith only [dis,mul_nonneg hp vp])
  obtain ⟨P,n,hn,hh,eq⟩:=cover _ qs i hi modi close sep x (sat.symm ▸ time) (sat.symm ▸ room x hx) (by rwa [sat])
  refine ⟨P,n,hn,⟨by linarith only [hh.1],by linarith only [hh.2]⟩,eq,x,hx,hχ,?_,weak⟩
  rw [eq,show x-(Y i (t-s)+p.layer.speed*(t-p.layer.epoch))= -(Y i (t-s)-(x-p.layer.speed*(t-p.layer.epoch))) by ring,abs_neg]
  exact tight

end KS.Stability
