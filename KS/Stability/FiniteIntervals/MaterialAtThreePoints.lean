import KS.Stability.Estimates.TwoFootEnvelope

open Filter

namespace KS.Stability

/-- Only the receiving point and the two attained feet need classical
derivatives. This permits calculation with an interval-clipped height. -/
theorem twoFootEnvelope_material_at_three_points {H : ℝ → ℝ → ℝ} {U e : ℝ → ℝ}
    {h L t x l r c p : ℝ}
    (hh : 0 < h) (hLip : ∀ᶠ s in nhds t, ∀ y z, |H s y - H s z| ≤ L * |y - z|)
    (hl : l < x) (hr : x < r)
    (hatt : twoFootEnvelope (H t) h x = twoFootAction (H t) h x l r ((x - l) / (r - l)))
    (hc : HasDerivAt (fun s => twoFootEnvelope (H s) h x) c t)
    (hp : HasDerivAt (twoFootEnvelope (H t) h) p x)
    (hHL : HasDerivAt (fun s => H s l) (e l - U l ^ 2 / 2) t)
    (hHX : HasDerivAt (fun s => H s x) (e x - U x ^ 2 / 2) t)
    (hHR : HasDerivAt (fun s => H s r) (e r - U r ^ 2 / 2) t)
    (hXL : HasDerivAt (H t) (U l) l) (hXX : HasDerivAt (H t) (U x) x)
    (hXR : HasDerivAt (H t) (U r) r) :
    let w := (x - l) / (r - l)
    let e_c := (1 - w) * e l + w * e r
    let dt := e x - U x ^ 2 / 2 - c
    let dx := U x - p
    HasDerivAt (fun s => H s x - twoFootEnvelope (H s) h x) dt t ∧
      HasDerivAt (fun y => H t y - twoFootEnvelope (H t) h y) dx x ∧
      dt + U x * dx =
        e x - e_c + (x - l) * (r - x) / (2 * h ^ 2) + (U x - p) ^ 2 / 2 := by
  dsimp only
  let w := (x - l) / (r - l)
  have hrl : 0 < r - l := sub_pos.mpr (hl.trans hr)
  have hw₀ : 0 ≤ w := (div_pos (sub_pos.mpr hl) hrl).le
  have hw₁ : w ≤ 1 := (div_le_one hrl).2 (by linarith only [hr])
  have hx : x = (1 - w) * l + w * r := by
    dsimp [w]
    field_simp [hrl.ne']
    ring
  have ht := twoFootEnvelope_time_derivative hh hLip hl.le hr.le hw₀ hw₁ hx hatt hc
    hHL hHR
  have hsp := twoFootEnvelope_space_derivative hh hLip.self_of_nhds hl hr hatt hp
  change p = liftedChordSlope (H t) h l r - x / h at hsp
  obtain ⟨htanL, htanR⟩ :=
    twoFootEnvelope_foot_tangents hh hLip.self_of_nhds hl hr hatt hXL hXR
  have huL : U l = p + (x - l) / h := by
    rw [sub_div]
    linarith only [htanL, hsp]
  have huR : U r = p + (x - r) / h := by
    rw [sub_div]
    linarith only [htanR, hsp]
  have hvariance :
      (1 - w) * U l ^ 2 + w * U r ^ 2 = p ^ 2 + (x - l) * (r - x) / h ^ 2 := by
    rw [huL, huR]
    dsimp [w]
    field_simp [hrl.ne', hh.ne']
    ring
  refine ⟨hHX.sub hc, hXX.sub hp, ?_⟩
  change e x - U x ^ 2 / 2 - c + U x * (U x - p) =
    e x - ((1 - w) * e l + w * e r) + (x - l) * (r - x) / (2 * h ^ 2) + (U x - p) ^ 2 / 2
  rw [show (x - l) * (r - x) / (2 * h ^ 2) = ((x - l) * (r - x) / h ^ 2) / 2 by ring]
  nlinarith only [ht, hvariance]


end KS.Stability
