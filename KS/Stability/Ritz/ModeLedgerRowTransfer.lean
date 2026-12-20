import KS.Stability.Ritz.ModeLedgerNominal
import KS.Stability.Ritz.ModeLedgerFields

open Metric
namespace KS.Stability.RitzModeLedger
open RitzReadoutData

private noncomputable def scaleRoot : ℝ := (sqrt:ℝ)/shotScale

private theorem scaleRoot_bounds : |scaleRoot-Real.sqrt 128| ≤ 1/10^20 ∧ |scaleRoot| ≤ 12 := by
  have lo : scaleRoot-1/10^20 ≤ Real.sqrt 128 := by
    apply (sq_le_sq₀ (by norm_num [scaleRoot,sqrt,shotScale]) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num [scaleRoot,sqrt,shotScale]
  have hi : Real.sqrt 128 ≤ scaleRoot+1/10^20 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num [scaleRoot,sqrt,shotScale])).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num [scaleRoot,sqrt,shotScale]
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,by norm_num [scaleRoot,sqrt,shotScale]⟩

private theorem wp_offset (v : ℤ) :
    (((125*v+ritzBase:ℤ):ℝ)/(125*ritzBase:ℤ)) =
    ritzNominal v+1/125 := by
  push_cast
  norm_num [ritzNominal,ritzBase]; ring

/-- Raw nominal tables and actual finite fields use the same geometric parity
row: sqrt(128) times Y or X+L*Y. The stored weight excludes 1/125. -/
theorem row_transfer (i : Fin 4096) (odd : Bool) (out : RitzReadoutSum)
    (F : Fin 4 → ℝ)
    (price : RitzReadoutMode.price i.val sqrt out (RitzSector0.sample i.val)
      (RitzSector1.sample i.val) = true)
    (err : ∀ j, |(RitzReadoutMode.channel out j:ℝ)/shotScale-F j| ≤ (cap j:ℝ)/10^10) :
    let a := nominalRow odd i.val
    let L := (i.val:ℝ)/128
    |F 0-ritzNominal a.x| ≤ 3/10^9 ∧ |F 1-ritzNominal a.y| ≤ 12/10^10 ∧
    |F 2-ritzNominal a.z| ≤ 3/10^9 ∧ |F 3-1/125-ritzNominal a.w| ≤ 5/10^9 ∧
    |(if odd then F 0+L*F 1 else F 1)*Real.sqrt 128-ritzNominal a.b| ≤ 5/10^7 := by
  intro a L
  let h := RitzSector0.sample i.val
  let g := RitzSector1.sample i.val
  let val := fun v : ℤ => (v:ℝ)/shotScale
  obtain ⟨rx,ry,rz,rwgt,even,oddE⟩ := RitzReadoutMode.price_real_errors i.val sqrt out h g price
  change |val out.x-ritzNominal h.x| ≤ _ at rx
  change |val out.y-ritzNominal h.y| ≤ _ at ry
  change |val out.z-ritzNominal h.z| ≤ _ at rz
  rw [wp_offset] at rwgt
  have ex : |val out.x-F 0| ≤ 26/10^10 := by simpa [val,cap,RitzReadoutMode.channel] using err 0
  have ey : |val out.y-F 1| ≤ 11/10^10 := by simpa [val,cap,RitzReadoutMode.channel] using err 1
  have ez : |val out.z-F 2| ≤ 26/10^10 := by simpa [val,cap,RitzReadoutMode.channel] using err 2
  have ew : |val out.w-F 3| ≤ 48/10^10 := by simpa [val,cap,RitzReadoutMode.channel] using err 3
  have exR : |F 0-val out.x| ≤ 26/10^10 := by rwa [abs_sub_comm]
  have eyR : |F 1-val out.y| ≤ 11/10^10 := by rwa [abs_sub_comm]
  have ezR : |F 2-val out.z| ≤ 26/10^10 := by rwa [abs_sub_comm]
  have ewR : |F 3-val out.w| ≤ 48/10^10 := by rwa [abs_sub_comm]
  have xe := (abs_sub_le (F 0) (val out.x) _).trans (add_le_add exR rx)
  have ye := (abs_sub_le (F 1) (val out.y) _).trans (add_le_add eyR ry)
  have ze := (abs_sub_le (F 2) (val out.z) _).trans (add_le_add ezR rz)
  have we := (abs_sub_le (F 3) (val out.w) _).trans (add_le_add ewR rwgt)
  have hx : |F 0-ritzNominal h.x| ≤ 3/10^9 := xe.trans (by norm_num)
  have hy : |F 1-ritzNominal h.y| ≤ 12/10^10 := ye.trans (by norm_num)
  have hz : |F 2-ritzNominal h.z| ≤ 3/10^9 := ze.trans (by norm_num)
  have hw : |F 3-1/125-ritzNominal h.w| ≤ 5/10^9 := by
    rw [show F 3-1/125-ritzNominal h.w = F 3-(ritzNominal h.w+1/125) by ring]
    exact we.trans (by norm_num)
  have ids : h.x=g.x ∧ h.y=g.y ∧ h.z=g.z ∧ h.w=g.w := by
    change RitzReadoutMode.price i.val sqrt out h g = true at price
    simp only [RitzReadoutMode.price,Bool.and_eq_true,beq_iff_eq] at price
    tauto
  have hl : 0 ≤ L := by dsimp [L]; positivity
  have hu : L ≤ 32 := by
    dsimp [L]
    have k : (i.val:ℝ) ≤ 4096 := by exact_mod_cast i.isLt.le
    linarith
  have B := nominal_row_bounds false i
  have fx : |F 0| ≤ 1 := by
    have H := (abs_add_le (F 0-ritzNominal h.x) (ritzNominal h.x)).trans (add_le_add hx B.2.2.2.1)
    rw [sub_add_cancel] at H; linarith
  have fy : |F 1| ≤ 1 := by
    have H := (abs_add_le (F 1-ritzNominal h.y) (ritzNominal h.y)).trans (add_le_add hy B.2.2.2.2)
    rw [sub_add_cancel] at H; linarith
  have sr := scaleRoot_bounds
  have p0 : (shotScale:ℝ) ≠ 0 := by norm_num [shotScale]
  have esm : |val out.y*scaleRoot-ritzNominal h.b| ≤ 1/10^11 := by
    convert even using 2; dsimp only [val,scaleRoot,ritzNominal]; push_cast; ring
  have osm : |(val out.x+L*val out.y)*scaleRoot-ritzNominal g.b| ≤ 1/10^11 := by
    convert oddE using 2; dsimp only [val,L,scaleRoot,ritzNominal]; push_cast; field_simp [p0]
  have approx {A B b : ℝ} (fa : |A| ≤ 33) (er : |B-A| ≤ 4/10^8)
      (close : |B*scaleRoot-b| ≤ 1/10^11) : |A*Real.sqrt 128-b| ≤ 5/10^7 := by
    have Q := mul_le_mul fa sr.1 (abs_nonneg _) (by norm_num)
    have J := mul_le_mul er sr.2 (abs_nonneg _) (by norm_num)
    have k1 : |A*(Real.sqrt 128-scaleRoot)| ≤ 33*(1/10^20) := by
      rw [abs_mul,abs_sub_comm]; exact Q
    have k2 : |(A-B)*scaleRoot| ≤ (4/10^8)*12 := by
      rw [abs_mul,abs_sub_comm]; exact J
    have Z := (abs_add_le (A*(Real.sqrt 128-scaleRoot)+(A-B)*scaleRoot) (B*scaleRoot-b)).trans
      (add_le_add ((abs_add_le ..).trans (add_le_add k1 k2)) close)
    rw [show A*(Real.sqrt 128-scaleRoot)+(A-B)*scaleRoot+(B*scaleRoot-b)=A*Real.sqrt 128-b by ring] at Z
    exact Z.trans (by norm_num)
  cases odd with
  | false =>
    exact ⟨hx,hy,hz,hw,approx (A := F 1) (B := val out.y) (fy.trans (by norm_num)) (ey.trans (by norm_num)) esm⟩
  | true =>
    have off := mul_le_mul hu ey (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 32)
    have ca : |F 0+L*F 1| ≤ 1 + 32*1 := (abs_add_le (F 0) (L*F 1)).trans
      (add_le_add fx (by rw [abs_mul,abs_of_nonneg hl];exact mul_le_mul hu fy (abs_nonneg _) (by norm_num)))
    have da : |(val out.x-F 0)+L*(val out.y-F 1)| ≤ 26/10^10+32*(11/10^10) := (abs_add_le (val out.x-F 0) (L*(val out.y-F 1))).trans
      (add_le_add ex (by rw [abs_mul,abs_of_nonneg hl];exact off))
    have D : |(val out.x+L*val out.y)-(F 0+L*F 1)| ≤ 4/10^8 := by
      rw [show (val out.x+L*val out.y)-(F 0+L*F 1)=(val out.x-F 0)+L*(val out.y-F 1) by ring]
      exact da.trans (by norm_num)
    rw [ids.1] at hx;rw [ids.2.1] at hy;rw [ids.2.2.1] at hz;rw [ids.2.2.2] at hw
    exact ⟨hx,hy,hz,hw,approx (ca.trans (by norm_num)) D osm⟩

end KS.Stability.RitzModeLedger
