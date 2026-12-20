import KS.Stability.DeepWings.ActualShapeReservedCurvature
open Set MeasureTheory Filter
namespace KS.Stability

/-- A fixed laboratory interval for an entire marker lifetime. The full
moving square test, its global minimum, its endpoint jets and the curvature
fee all use this same interval. The drift contributes only to its endpoints. -/
theorem separated_scale_receiver_clock_box {a b rad M drift epoch : ℝ} (rp : 0<rad)
    (vp : 0≤M) (Y : ℝ→ℝ) (travel : ∀ t∈Icc a b,|Y t-Y a|≤M*(t-a))
    (η : ℝ→ℝ) (outside : ∀ x,2< |x| → η x=0) :
    let z:=fun t=>Y t+drift*(t-epoch)
    let W:=(M+|drift|)*(b-a)+3*rad
    let l:=z a-W
    let u:=z a+W
    ∀ t∈Icc a b,let ψ:=fun x=>η ((x-z t)/rad)
    l<z t-2*rad ∧ z t+2*rad<u ∧
    (∀ x∈({l,u}:Set ℝ),∀ n : ℕ,iteratedDeriv n ψ x=0) ∧
    ∀ h : ℝ→ℝ,Continuous h → Continuous η →
      (∫ x in l..u,(ψ x)^2*h x)=(∫ x,(ψ x)^2*h x) := by
  intro z W l u t ht ψ
  have dt : 0≤t-a:=sub_nonneg.mpr ht.1
  have eq : z t-z a=(Y t-Y a)+drift*(t-a):=by dsimp only [z];ring
  have motion:=abs_add_le (Y t-Y a) (drift*(t-a))
  rw [←eq,abs_mul,abs_of_nonneg dt] at motion
  have rad' : |z t-z a|≤(M+|drift|)*(b-a):=by
    have H:=mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) (add_nonneg vp (abs_nonneg drift))
    nlinarith only [travel t ht,motion,H]
  obtain ⟨le,ge⟩:=abs_le.mp rad'
  have left : l<z t-2*rad:=by dsimp only [l,W];linarith
  have right : z t+2*rad<u:=by dsimp only [u,W];linarith
  have off (x:ℝ) (h:2*rad< |x-z t|):ψ x=0:=outside _ (by rw [abs_div,abs_of_pos rp,lt_div_iff₀ rp];exact h)
  have ofn (x:ℝ) (hx:x∉Ioc l u) : ψ x=0:=by
    apply off x
    exact lt_of_not_ge (fun e=>hx ⟨by linarith only [left,(abs_le.mp e).1],by linarith only [right,(abs_le.mp e).2]⟩)
  have ns (x:ℝ) (hx:2*rad< |x-z t|) : ψ=ᶠ[nhds x] (fun _=>0):=by
    have co : Continuous (fun x:ℝ=>|x-z t|):=(continuous_id.sub continuous_const).abs
    filter_upwards [continuousAt_const.eventually_lt co.continuousAt hx] with y yy
    exact off y yy
  refine ⟨left,right,?_,?_⟩
  · intro x hx n
    have d : 2*rad< |x-z t|:=by
      rcases (show x=l ∨ x=u by simpa only [mem_insert_iff,mem_singleton_iff] using hx) with e|e
      · rw [e];exact lt_of_not_ge (fun h=>by linarith only [left,(abs_le.mp h).1])
      · rw [e];exact lt_of_not_ge (fun h=>by linarith only [right,(abs_le.mp h).2])
    rw [Filter.EventuallyEq.iteratedDeriv_eq n (ns x d)]
    cases n <;> simp
  · intro h hc ec
    rw [intervalIntegral.integral_of_le (by linarith only [left,right,rp] : l≤u)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx;simp only [ofn x hx,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul]

end KS.Stability

