import KS.Stability.Reverse.JointLocalMeasuredMargin
open Set
namespace KS.Stability

/-- Monotonicity comparison over the fixed macro-window. Sources are
enlarged by a fixed factor before the physical scale is selected. -/
theorem reverse_joint_local_macro_comparison {h T₀ T M H step E : ℝ} (hp : 0<h)
    (tp : 0<T₀) (hT : T∈Icc T₀ (2*T₀)) (mp : 0≤M) (Hp : 0≤H)
    (sp : 0≤step) (Ep : 0<E) :
    let ρ := Real.sqrt (E/h)*Real.sqrt T
    let r := Real.sqrt ((16*E)/h)*Real.sqrt T₀
    let K := max (step/T) ((H+2*h*M)/(h+T))+6*ρ
    let K₀ := max (step/T₀) ((H+2*h*M)/(h+T₀))+6*r
    let e := E*T
    let e₀ := (16*E)*T₀
    let d := Real.sqrt (e*h)
    let d₀ := Real.sqrt (e₀*h)
    h*ρ+(h+8*T)*ρ≤h*r+(h+8*T₀)*r ∧ K≤K₀ ∧
      (2*h*M+h*M)/(h+T)+4*e/d+2*d/h≤(2*h*M+h*M)/(h+T₀)+4*e₀/d₀+2*d₀/h := by
  intro ρ r K K₀ e e₀ d d₀
  have tpos := tp.trans_le hT.1
  have pos : 0≤ρ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have root : Real.sqrt T≤2*Real.sqrt T₀ := by
    rw [show (2:ℝ)=Real.sqrt 4 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)],←Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
    apply Real.sqrt_le_sqrt; linarith only [hT.2,tp]
  have re : r=4*Real.sqrt (E/h)*Real.sqrt T₀ := by
    dsimp only [r]; rw [show 16*E/h=16*(E/h) by ring,Real.sqrt_mul (by norm_num : (0:ℝ)≤16),show (16:ℝ)=4^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤4)]
  have two : 2*ρ≤r := by rw [re]; dsimp only [ρ]; nlinarith only [mul_le_mul_of_nonneg_left root (Real.sqrt_nonneg (E/h))]
  have P := div_le_div_of_nonneg_left sp tp hT.1
  have Q (m : ℝ) (mn : 0≤m) := div_le_div_of_nonneg_left mn (add_pos hp tp) (add_le_add_right hT.1 h)
  have balances (E T : ℝ) (Ep : 0<E) (Tp : 0<T) :
      4*(E*T)/Real.sqrt (E*T*h)+2*Real.sqrt (E*T*h)/h=6*(Real.sqrt (E/h)*Real.sqrt T) := by
    let r := Real.sqrt (E/h)*Real.sqrt T
    have rr : 0<r := mul_pos (Real.sqrt_pos.mpr (div_pos Ep hp)) (Real.sqrt_pos.mpr Tp)
    have sq : r^2=E*T/h := by dsimp only [r]; rw [mul_pow,Real.sq_sqrt (div_pos Ep hp).le,Real.sq_sqrt Tp.le]; ring
    have eq : Real.sqrt (E*T*h)=h*r := by
      apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hp.le rr.le)).mp
      rw [mul_pow,Real.sq_sqrt (by positivity),sq]; field_simp
    change _=6*r
    rw [eq]; field_simp [rr.ne']; field_simp at sq; nlinarith only [sq]
  refine ⟨?_,?_,?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right hT.2 pos,mul_le_mul_of_nonneg_left two tp.le,
      mul_le_mul_of_nonneg_left two hp.le,mul_nonneg hp.le pos]
  · dsimp only [K,K₀]; nlinarith only [max_le_max P (Q _ (by positivity : 0≤H+2*h*M)),two,pos]
  · have c := Q _ (show 0≤2*h*M+h*M by positivity)
    have b := balances E T Ep tpos
    have b₀ := balances (16*E) T₀ (by positivity) tp
    change 4*e/d+2*d/h=6*ρ at b
    change 4*e₀/d₀+2*d₀/h=6*r at b₀
    linarith only [c,b,b₀,two,pos]

end KS.Stability

