import KS.Stability.Ritz.FiniteHalfFields
import KS.Stability.Ritz.ContinuousCosts
import KS.Stability.Ritz.SpaceTailPrice
import KS.Stability.Ritz.ActualHighModes
import KS.Stability.Ritz.PhysicalComplement
open Set MeasureTheory Finset Metric
namespace KS.Stability.RitzGram
open RitzFiniteFields

theorem actual_mixed_price {r ε:ℝ} (ep:0≤ε) (small:ε≤1/10^19) (rl:99/100≤r) (ru:r≤1) (rt:r^3+ε*r=1)
    {p:ℝ×ℝ} (hp:p∈closedBall ShotIntegerCertificate.centerP (1/10^10:ℝ)) (odd:Bool) (g P:ℝ→ℝ) :
    let z:ℂ:=⟨r/2,Real.sqrt (3*r^2+4*ε)/2⟩
    let V:=field z (ritzPotentialModes ε z (shotArg p))
    let D:=field z (ritzSecondModes ε z (shotArg p))
    let T:=field z (col ε z (shotArg p) .t)
    let Y:=field z (col ε z (shotArg p) .y)
    let b:=shockRitzFreeRow V D odd
    let c:=shockRitzFreeScalar V D odd
    let μ:=volume.restrict (Ioc (0:ℝ) 32)
    MemLp P 2 μ → IntervalIntegrable g volume 0 32 → IntervalIntegrable (fun x=>(g x)^2) volume 0 32 →
    (∀ i:ℕ,i<4096→ (∫ s in (i:ℝ)*(1/128)..((i:ℝ)+1)*(1/128),g s)=0) →
    |(∫ t,P t*(∫ s,shockRitzKernel T Y s t*g s ∂μ) ∂μ)-(∫ s,b s*g s ∂μ)*(∫ s,b s*P s ∂μ)/c|≤
    (1.6*0.005547)*Real.sqrt (∫ s,(g s)^2 ∂μ)*Real.sqrt (∫ s,(P s)^2 ∂μ) := by
  intro z V D T Y b c μ pm gi ge zero
  let ζ:=shotArg p
  let Q:=field z (col ε z ζ .q)
  let A:=field z (col ε z ζ .v)
  let M:=fun x:ℝ=>x*(Y x)^2+x*(Q x)^2+x^2*Q x*A x+(x^3/3)*(A x)^2
  obtain ⟨vc,dc,ints,tr,yr,ar,qr,ym,am,bi,di,ac⟩:=finite_half_fields ε z ζ (by change 0<r/2;linarith) odd
  obtain ⟨bn,dn,Im,bm⟩:=continuous_costs_at_argument ep small rl ru rt hp odd
  have B:(∫ s,(b s)^2 ∂ritzHalfMeasure)≤0.302:=bn.trans (by cases odd <;> norm_num)
  have E:(∫ s,(deriv b s)^2 ∂ritzHalfMeasure)≤0.842:=dn.trans (by cases odd <;> norm_num)
  have cs:0.39≤c:=(rank_at_argument ep small rl ru rt hp odd).1
  have cpos:0<c:=by linarith
  have d0:IntegrableOn D (Ioi 0) volume:=by simpa only [D,pow_zero,one_mul] using (ints 0).2
  have v0:IntegrableOn V (Ioi 0) volume:=by simpa only [V,pow_zero,one_mul] using (ints 0).1
  have v1:IntegrableOn (fun s=>s*V s) (Ioi 0) volume:=by simpa only [V,pow_one] using (ints 1).1
  have v2:IntegrableOn (fun s=>s^2*V s) (Ioi 0) volume:=(ints 2).1
  have K:=shock_ritz_script_cross V D b g P 4096 (h:=1/128) (by norm_num) cpos vc dc v0 v1 v2 d0 bi di
  let y:=fun x=>∫ u in Ici x,V u*(u-x)
  let t:=fun x=>(∫ u in Ici x,V u*(u-x)^2)+∫ u in Ici x,D u
  let a:=fun x=>∫ u in Ici x,V u
  have eqY:y=Y:=(funext yr).symm
  have eqT:t=T:=(funext tr).symm
  have eqA:a=A:=(funext ar).symm
  have eqQ (x:ℝ):Y x+D x=Q x:=(qr x).symm
  let NF:=fun (f:ℝ→ℝ)=>Real.sqrt (∫ s,(f s)^2 ∂ritzHalfMeasure)
  let N:=fun (f:ℝ→ℝ)=>Real.sqrt (∫ s,(f s)^2 ∂μ)
  have mm : (fun s:ℝ=>s*(∫ x in Ici s,V x*(x-s))^2+s*((∫ x in Ici s,V x*(x-s))+D s)^2+
      s^2*((∫ x in Ici s,V x*(x-s))+D s)*(∫ x in Ici s,V x)+(s^3/3)*(∫ x in Ici s,V x)^2)=M := by
    change (fun s:ℝ=>s*(y s)^2+s*(y s+D s)^2+s^2*(y s+D s)*a s+(s^3/3)*(a s)^2)=M
    rw [eqY,eqA]
    funext s;dsimp only [M];rw [eqQ]
  dsimp only [t] at eqT
  dsimp only [y] at eqY
  dsimp only [a] at eqA
  simp only [mm,eqY,eqA,eqT,show ((4096:ℕ):ℝ)*(1/128)=32 by norm_num] at K
  have bound:=K ym am Im (ac _) pm gi ge zero
  let U:=Real.sqrt (∫ s,M s ∂ritzHalfMeasure)
  change _≤((1/128)/2)*(U+NF (deriv b)*NF b/c)*N g*N P at bound
  apply bound.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  have bu:U≤0.962:=by apply Real.sqrt_le_iff.mpr;exact ⟨by norm_num,bm.trans (by norm_num)⟩
  have nd:NF (deriv b)≤0.918:=by apply Real.sqrt_le_iff.mpr;exact ⟨by norm_num,E.trans (by norm_num)⟩
  have nb:NF b≤0.550:=by apply Real.sqrt_le_iff.mpr;exact ⟨by norm_num,B.trans (by norm_num)⟩
  have rank:NF (deriv b)*NF b/c≤1.295:=by
    apply (div_le_iff₀ cpos).mpr
    have H:=mul_le_mul nd nb (Real.sqrt_nonneg _) (by norm_num)
    linarith only [H,cs]
  linarith only [bu,rank]
end KS.Stability.RitzGram
