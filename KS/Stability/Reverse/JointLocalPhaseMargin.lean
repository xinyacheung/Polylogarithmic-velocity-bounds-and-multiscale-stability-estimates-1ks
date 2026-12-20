import KS.Stability.Reverse.JointActualWingPhaseFromSplit
open Set
namespace KS.Stability

/-- Uniform physical inequalities sufficient for a true measured phase
to lie in the middle half of the two sampling flanks. -/
theorem reverse_joint_local_phase_margin {h M a K B rad k Z J I : ℝ}
    (hp : 0<h) (mp : 0<M) (ap : 0<a) (am : a≤M) (Kn : 0≤K) (KM : K≤M)
    (Bn : 0≤B) (radp : 0<rad) (kp : 0<k) (zn : 0≤Z) (Jn : 0≤J) (In : 0≤I)
    (slope : K+(M*h*K)*(B/rad)≤a/4)
    (edge : 16*(8+J)*h*M^2≤a*rad)
    (profile : 8*(5+Z)*I*M≤a*k*rad) :
    let g := a-(K+(M*h*K)*(B/rad))
    let E := (2*M+g)*(2*h*M)+(M*h*K)*(2+J)
    let C := a*(4*M+a*(Z+1))*k⁻¹*I
    0<g ∧ 2*C<4*a*(g*rad-E) ∧ ∀ z : ℝ,
      4*a*g*|z|≤4*a*E+2*C → |z|≤rad/2 := by
  intro g E C
  have loss : 0≤K+(M*h*K)*(B/rad) := by positivity
  have gm : g≤M := by dsimp only [g]; linarith only [loss,am]
  have ga : 3*a/4≤g := by dsimp only [g]; linarith only [slope]
  have gp : 0<g := by linarith only [ap,ga]
  have e : E≤a*rad/16 := by
    have q := mul_le_mul_of_nonneg_right KM (mul_nonneg (mul_nonneg hp.le mp.le) (show 0≤2+J by positivity))
    have c := mul_le_mul_of_nonneg_right gm (mul_nonneg hp.le mp.le)
    dsimp only [E]; nlinarith only [q,c,edge]
  have wave : 4*M+a*(Z+1)≤(5+Z)*M := by nlinarith only [mul_le_mul_of_nonneg_right am (show 0≤Z+1 by positivity)]
  have c : C≤a^2*rad/8 := by
    dsimp only [C]; rw [show a*(4*M+a*(Z+1))*k⁻¹*I=(a*(4*M+a*(Z+1))*I)/k by ring]
    apply (div_le_iff₀ kp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right wave (mul_nonneg ap.le In),mul_le_mul_of_nonneg_left profile ap.le]
  have hgr := mul_le_mul_of_nonneg_right ga (mul_nonneg ap.le radp.le)
  have he := mul_le_mul_of_nonneg_left e ap.le
  have positive := mul_pos (sq_pos_of_pos ap) radp
  refine ⟨gp,by nlinarith only [he,hgr,c,positive],?_⟩
  intro z hz
  by_contra! over
  have product := mul_lt_mul_of_pos_left over (mul_pos ap gp)
  nlinarith only [product,hz,hgr,he,c,positive]

end KS.Stability
