import KS.Stability.SeparatedScales.ReceiverStrongOuter
open Set Filter
namespace KS.Stability

/-- Fixed choices for the three curvature and trace reserves. The
positive mass error on the whole outer box is a prescribed small
fraction of the physical depth, uniformly before the grid. -/
theorem separated_scale_receiver_strong_rate {c d loss low ν Bm B₂ B₀ Dg : ℝ}
    (wg : loss<4*c/3) (fg : loss+4*c<d) (c1 : c≤1) (lp : 0<low) (np : 0<ν)
    (_bm : 0≤Bm) (b2 : 0≤B₂) (_b0 : 0≤B₀) (gp : 0≤Dg) :
    let γ:=ν/(8*(Dg+1))
    let η₀:=min ν low/16
    0<γ ∧ 0<η₀ ∧ ∀ᶠ V : ℝ in atTop,
    let K:=V^(1-c)
    let W:=1+2*B₂*K^(2/3:ℝ)
    let P:=B₀*K^(4/3:ℝ)/2
    ((P+(W/2)^2/η₀)/low+Bm*V^(4/3+4*c-d))≤V^(4/3-loss)/65536 ∧
    ∀ B κ H τ : ℝ,B*Real.exp (-(κ/2)*H)≤ν/8 → 17*H^4*τ≤ν/8 →
      let ν₀:=ν-B*Real.exp (-(κ/2)*H)-17*H^4*τ-γ*Dg
      ν/2≤ν₀ ∧ min ν low/4≤min ν₀ low-2*η₀ := by
  intro γ η₀
  have minp:=lt_min np lp
  have ep : 0<η₀:=div_pos minp (by norm_num)
  have gpos : 0<γ:=div_pos np (by positivity)
  have γcap : γ*Dg≤ν/8:=by
    have le:=mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (show (0:ℝ)≤1 by norm_num) : Dg≤Dg+1) gpos.le
    apply le.trans_eq
    dsimp only [γ];field_simp
  let C:=(B₀/2+(1+2*B₂)^2/4/η₀)/low
  have absorb (a b A : ℝ) (ab : a<b) : ∀ᶠ V : ℝ in atTop,A*V^a≤V^b/131072 := by
    filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_rpow_atTop (sub_pos.mpr ab)).eventually (eventually_ge_atTop (131072*A))] with V vp big
    have e:=mul_le_mul_of_nonneg_right big (Real.rpow_nonneg vp.le a)
    rw [←Real.rpow_add vp,sub_add_cancel] at e;linarith only [e]
  refine ⟨gpos,ep,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),absorb ((1-c)*(4/3)) (4/3-loss) C (by linarith only [wg]),
    absorb (4/3+4*c-d) (4/3-loss) Bm (by linarith only [fg])] with V V1 a b
  intro K W P
  have vp:=zero_lt_one.trans_le V1
  have K1 : 1≤K:=Real.one_le_rpow V1 (sub_nonneg.mpr c1)
  have ks : 1≤K^(2/3:ℝ):=Real.one_le_rpow K1 (by norm_num)
  have lim : W≤(1+2*B₂)*K^(2/3:ℝ):=by dsimp only [W];linarith only [ks]
  have sq := pow_le_pow_left₀ (show 0≤W by dsimp only [W];positivity) lim 2
  rw [mul_pow,←Real.rpow_mul_natCast (zero_le_one.trans K1),show (2/3:ℝ)*(2:ℕ)=4/3 by norm_num] at sq
  have main : (P+(W/2)^2/η₀)/low≤C*K^(4/3:ℝ):=by
    apply (div_le_iff₀ lp).mpr
    have s:=div_le_div_of_nonneg_right sq ep.le
    dsimp only [P,C];field_simp; nlinarith only [sq]
  have re : K^(4/3:ℝ)=V^((1-c)*(4/3)):=(Real.rpow_mul vp.le _ _).symm
  rw [re] at main
  refine ⟨by linarith only [main,a,b],?_⟩
  intro B κ H τ tail fit ν₀
  have νb : ν/2≤ν₀:=by dsimp only [ν₀];linarith only [tail,fit,γcap,np]
  refine ⟨νb,?_⟩
  have mm : min ν low/2≤min ν₀ low:=le_min (by linarith only [νb,min_le_left ν low]) (by linarith only [min_le_right ν low,lp])
  dsimp only [η₀];linarith only [mm,minp]

end KS.Stability
