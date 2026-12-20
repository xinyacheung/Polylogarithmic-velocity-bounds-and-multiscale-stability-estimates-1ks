import KS.Stability.Ritz.Sector0Certified
import KS.Stability.Ritz.Sector1Certified
import KS.Stability.Ritz.ReadoutRealError

namespace KS.Stability.RitzModeLedger
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def nominalRow (odd : Bool) (i : ℕ) :=
  if odd then RitzSector1.sample i else RitzSector0.sample i

noncomputable def affine (odd : Bool) : ℝ := ritzNominal (if odd then RitzSector1.affine else RitzSector0.affine)

private def rowCheck (a : RitzCell) : Bool :=
  decide (20 * |a.b| ≤ ritzBase ∧ 65 * ritzBase ≤ 100 * a.w ∧ a.w ≤ ritzBase ∧
    100 * |a.x| ≤ ritzBase ∧ 100 * |a.y| ≤ ritzBase)

private theorem check0_0 : RitzSector0.block0.all rowCheck = true := by decide
private theorem check0_1 : RitzSector0.block1.all rowCheck = true := by decide
private theorem check0_2 : RitzSector0.block2.all rowCheck = true := by decide
private theorem check0_3 : RitzSector0.block3.all rowCheck = true := by decide
private theorem check0_4 : RitzSector0.block4.all rowCheck = true := by decide
private theorem check0_5 : RitzSector0.block5.all rowCheck = true := by decide
private theorem check0_6 : RitzSector0.block6.all rowCheck = true := by decide
private theorem check0_7 : RitzSector0.block7.all rowCheck = true := by decide
private theorem check0_8 : RitzSector0.block8.all rowCheck = true := by decide
private theorem check0_9 : RitzSector0.block9.all rowCheck = true := by decide
private theorem check0_10 : RitzSector0.block10.all rowCheck = true := by decide
private theorem check0_11 : RitzSector0.block11.all rowCheck = true := by decide
private theorem check0_12 : RitzSector0.block12.all rowCheck = true := by decide
private theorem check0_13 : RitzSector0.block13.all rowCheck = true := by decide
private theorem check0_14 : RitzSector0.block14.all rowCheck = true := by decide
private theorem check0_15 : RitzSector0.block15.all rowCheck = true := by decide
private theorem check0_16 : RitzSector0.block16.all rowCheck = true := by decide
private theorem check0_17 : RitzSector0.block17.all rowCheck = true := by decide
private theorem check0_18 : RitzSector0.block18.all rowCheck = true := by decide
private theorem check0_19 : RitzSector0.block19.all rowCheck = true := by decide
private theorem check0_20 : RitzSector0.block20.all rowCheck = true := by decide
private theorem check0_21 : RitzSector0.block21.all rowCheck = true := by decide
private theorem check0_22 : RitzSector0.block22.all rowCheck = true := by decide
private theorem check0_23 : RitzSector0.block23.all rowCheck = true := by decide
private theorem check0_24 : RitzSector0.block24.all rowCheck = true := by decide
private theorem check0_25 : RitzSector0.block25.all rowCheck = true := by decide
private theorem check0_26 : RitzSector0.block26.all rowCheck = true := by decide
private theorem check0_27 : RitzSector0.block27.all rowCheck = true := by decide
private theorem check0_28 : RitzSector0.block28.all rowCheck = true := by decide
private theorem check0_29 : RitzSector0.block29.all rowCheck = true := by decide
private theorem check0_30 : RitzSector0.block30.all rowCheck = true := by decide
private theorem check0_31 : RitzSector0.block31.all rowCheck = true := by decide
private theorem check0_32 : RitzSector0.block32.all rowCheck = true := by decide
private theorem check0_33 : RitzSector0.block33.all rowCheck = true := by decide
private theorem check0_34 : RitzSector0.block34.all rowCheck = true := by decide
private theorem check0_35 : RitzSector0.block35.all rowCheck = true := by decide
private theorem check0_36 : RitzSector0.block36.all rowCheck = true := by decide
private theorem check0_37 : RitzSector0.block37.all rowCheck = true := by decide
private theorem check0_38 : RitzSector0.block38.all rowCheck = true := by decide
private theorem check0_39 : RitzSector0.block39.all rowCheck = true := by decide
private theorem check0_40 : RitzSector0.block40.all rowCheck = true := by decide
private theorem check0_41 : RitzSector0.block41.all rowCheck = true := by decide
private theorem check0_42 : RitzSector0.block42.all rowCheck = true := by decide
private theorem check0_43 : RitzSector0.block43.all rowCheck = true := by decide
private theorem check0_44 : RitzSector0.block44.all rowCheck = true := by decide
private theorem check0_45 : RitzSector0.block45.all rowCheck = true := by decide
private theorem check0_46 : RitzSector0.block46.all rowCheck = true := by decide
private theorem check0_47 : RitzSector0.block47.all rowCheck = true := by decide
private theorem check0_48 : RitzSector0.block48.all rowCheck = true := by decide
private theorem check0_49 : RitzSector0.block49.all rowCheck = true := by decide
private theorem check0_50 : RitzSector0.block50.all rowCheck = true := by decide
private theorem check0_51 : RitzSector0.block51.all rowCheck = true := by decide
private theorem check0_52 : RitzSector0.block52.all rowCheck = true := by decide
private theorem check0_53 : RitzSector0.block53.all rowCheck = true := by decide
private theorem check0_54 : RitzSector0.block54.all rowCheck = true := by decide
private theorem check0_55 : RitzSector0.block55.all rowCheck = true := by decide
private theorem check0_56 : RitzSector0.block56.all rowCheck = true := by decide
private theorem check0_57 : RitzSector0.block57.all rowCheck = true := by decide
private theorem check0_58 : RitzSector0.block58.all rowCheck = true := by decide
private theorem check0_59 : RitzSector0.block59.all rowCheck = true := by decide
private theorem check0_60 : RitzSector0.block60.all rowCheck = true := by decide
private theorem check0_61 : RitzSector0.block61.all rowCheck = true := by decide
private theorem check0_62 : RitzSector0.block62.all rowCheck = true := by decide
private theorem check0_63 : RitzSector0.block63.all rowCheck = true := by decide
private theorem rowChecks0 : RitzSector0.suffix0.all rowCheck = true := by
  simp only [RitzSector0.suffix0,RitzSector0.suffix1,RitzSector0.suffix2,RitzSector0.suffix3,RitzSector0.suffix4,RitzSector0.suffix5,RitzSector0.suffix6,RitzSector0.suffix7,RitzSector0.piece0,RitzSector0.piece1,RitzSector0.piece2,RitzSector0.piece3,RitzSector0.piece4,RitzSector0.piece5,RitzSector0.piece6,RitzSector0.piece7,RitzSector0.piece8,RitzSector0.piece9,RitzSector0.piece10,RitzSector0.piece11,RitzSector0.piece12,RitzSector0.piece13,RitzSector0.piece14,RitzSector0.piece15,RitzSector0.piece16,RitzSector0.piece17,RitzSector0.piece18,RitzSector0.piece19,RitzSector0.piece20,RitzSector0.piece21,RitzSector0.piece22,RitzSector0.piece23,RitzSector0.piece24,RitzSector0.piece25,RitzSector0.piece26,RitzSector0.piece27,RitzSector0.piece28,RitzSector0.piece29,RitzSector0.piece30,RitzSector0.piece31,RitzSector0.piece32,RitzSector0.piece33,RitzSector0.piece34,RitzSector0.piece35,RitzSector0.piece36,RitzSector0.piece37,RitzSector0.piece38,RitzSector0.piece39,RitzSector0.piece40,RitzSector0.piece41,RitzSector0.piece42,RitzSector0.piece43,RitzSector0.piece44,RitzSector0.piece45,RitzSector0.piece46,RitzSector0.piece47,RitzSector0.piece48,RitzSector0.piece49,RitzSector0.piece50,RitzSector0.piece51,RitzSector0.piece52,RitzSector0.piece53,RitzSector0.piece54,RitzSector0.piece55,RitzSector0.piece56,RitzSector0.piece57,RitzSector0.piece58,RitzSector0.piece59,RitzSector0.piece60,RitzSector0.piece61,RitzSector0.piece62,RitzSector0.piece63,List.all_append,check0_0,check0_1,check0_2,check0_3,check0_4,check0_5,check0_6,check0_7,check0_8,check0_9,check0_10,check0_11,check0_12,check0_13,check0_14,check0_15,check0_16,check0_17,check0_18,check0_19,check0_20,check0_21,check0_22,check0_23,check0_24,check0_25,check0_26,check0_27,check0_28,check0_29,check0_30,check0_31,check0_32,check0_33,check0_34,check0_35,check0_36,check0_37,check0_38,check0_39,check0_40,check0_41,check0_42,check0_43,check0_44,check0_45,check0_46,check0_47,check0_48,check0_49,check0_50,check0_51,check0_52,check0_53,check0_54,check0_55,check0_56,check0_57,check0_58,check0_59,check0_60,check0_61,check0_62,check0_63,Bool.true_and]
private theorem check1_0 : RitzSector1.block0.all rowCheck = true := by decide
private theorem check1_1 : RitzSector1.block1.all rowCheck = true := by decide
private theorem check1_2 : RitzSector1.block2.all rowCheck = true := by decide
private theorem check1_3 : RitzSector1.block3.all rowCheck = true := by decide
private theorem check1_4 : RitzSector1.block4.all rowCheck = true := by decide
private theorem check1_5 : RitzSector1.block5.all rowCheck = true := by decide
private theorem check1_6 : RitzSector1.block6.all rowCheck = true := by decide
private theorem check1_7 : RitzSector1.block7.all rowCheck = true := by decide
private theorem check1_8 : RitzSector1.block8.all rowCheck = true := by decide
private theorem check1_9 : RitzSector1.block9.all rowCheck = true := by decide
private theorem check1_10 : RitzSector1.block10.all rowCheck = true := by decide
private theorem check1_11 : RitzSector1.block11.all rowCheck = true := by decide
private theorem check1_12 : RitzSector1.block12.all rowCheck = true := by decide
private theorem check1_13 : RitzSector1.block13.all rowCheck = true := by decide
private theorem check1_14 : RitzSector1.block14.all rowCheck = true := by decide
private theorem check1_15 : RitzSector1.block15.all rowCheck = true := by decide
private theorem check1_16 : RitzSector1.block16.all rowCheck = true := by decide
private theorem check1_17 : RitzSector1.block17.all rowCheck = true := by decide
private theorem check1_18 : RitzSector1.block18.all rowCheck = true := by decide
private theorem check1_19 : RitzSector1.block19.all rowCheck = true := by decide
private theorem check1_20 : RitzSector1.block20.all rowCheck = true := by decide
private theorem check1_21 : RitzSector1.block21.all rowCheck = true := by decide
private theorem check1_22 : RitzSector1.block22.all rowCheck = true := by decide
private theorem check1_23 : RitzSector1.block23.all rowCheck = true := by decide
private theorem check1_24 : RitzSector1.block24.all rowCheck = true := by decide
private theorem check1_25 : RitzSector1.block25.all rowCheck = true := by decide
private theorem check1_26 : RitzSector1.block26.all rowCheck = true := by decide
private theorem check1_27 : RitzSector1.block27.all rowCheck = true := by decide
private theorem check1_28 : RitzSector1.block28.all rowCheck = true := by decide
private theorem check1_29 : RitzSector1.block29.all rowCheck = true := by decide
private theorem check1_30 : RitzSector1.block30.all rowCheck = true := by decide
private theorem check1_31 : RitzSector1.block31.all rowCheck = true := by decide
private theorem check1_32 : RitzSector1.block32.all rowCheck = true := by decide
private theorem check1_33 : RitzSector1.block33.all rowCheck = true := by decide
private theorem check1_34 : RitzSector1.block34.all rowCheck = true := by decide
private theorem check1_35 : RitzSector1.block35.all rowCheck = true := by decide
private theorem check1_36 : RitzSector1.block36.all rowCheck = true := by decide
private theorem check1_37 : RitzSector1.block37.all rowCheck = true := by decide
private theorem check1_38 : RitzSector1.block38.all rowCheck = true := by decide
private theorem check1_39 : RitzSector1.block39.all rowCheck = true := by decide
private theorem check1_40 : RitzSector1.block40.all rowCheck = true := by decide
private theorem check1_41 : RitzSector1.block41.all rowCheck = true := by decide
private theorem check1_42 : RitzSector1.block42.all rowCheck = true := by decide
private theorem check1_43 : RitzSector1.block43.all rowCheck = true := by decide
private theorem check1_44 : RitzSector1.block44.all rowCheck = true := by decide
private theorem check1_45 : RitzSector1.block45.all rowCheck = true := by decide
private theorem check1_46 : RitzSector1.block46.all rowCheck = true := by decide
private theorem check1_47 : RitzSector1.block47.all rowCheck = true := by decide
private theorem check1_48 : RitzSector1.block48.all rowCheck = true := by decide
private theorem check1_49 : RitzSector1.block49.all rowCheck = true := by decide
private theorem check1_50 : RitzSector1.block50.all rowCheck = true := by decide
private theorem check1_51 : RitzSector1.block51.all rowCheck = true := by decide
private theorem check1_52 : RitzSector1.block52.all rowCheck = true := by decide
private theorem check1_53 : RitzSector1.block53.all rowCheck = true := by decide
private theorem check1_54 : RitzSector1.block54.all rowCheck = true := by decide
private theorem check1_55 : RitzSector1.block55.all rowCheck = true := by decide
private theorem check1_56 : RitzSector1.block56.all rowCheck = true := by decide
private theorem check1_57 : RitzSector1.block57.all rowCheck = true := by decide
private theorem check1_58 : RitzSector1.block58.all rowCheck = true := by decide
private theorem check1_59 : RitzSector1.block59.all rowCheck = true := by decide
private theorem check1_60 : RitzSector1.block60.all rowCheck = true := by decide
private theorem check1_61 : RitzSector1.block61.all rowCheck = true := by decide
private theorem check1_62 : RitzSector1.block62.all rowCheck = true := by decide
private theorem check1_63 : RitzSector1.block63.all rowCheck = true := by decide
private theorem rowChecks1 : RitzSector1.suffix0.all rowCheck = true := by
  simp only [RitzSector1.suffix0,RitzSector1.suffix1,RitzSector1.suffix2,RitzSector1.suffix3,RitzSector1.suffix4,RitzSector1.suffix5,RitzSector1.suffix6,RitzSector1.suffix7,RitzSector1.piece0,RitzSector1.piece1,RitzSector1.piece2,RitzSector1.piece3,RitzSector1.piece4,RitzSector1.piece5,RitzSector1.piece6,RitzSector1.piece7,RitzSector1.piece8,RitzSector1.piece9,RitzSector1.piece10,RitzSector1.piece11,RitzSector1.piece12,RitzSector1.piece13,RitzSector1.piece14,RitzSector1.piece15,RitzSector1.piece16,RitzSector1.piece17,RitzSector1.piece18,RitzSector1.piece19,RitzSector1.piece20,RitzSector1.piece21,RitzSector1.piece22,RitzSector1.piece23,RitzSector1.piece24,RitzSector1.piece25,RitzSector1.piece26,RitzSector1.piece27,RitzSector1.piece28,RitzSector1.piece29,RitzSector1.piece30,RitzSector1.piece31,RitzSector1.piece32,RitzSector1.piece33,RitzSector1.piece34,RitzSector1.piece35,RitzSector1.piece36,RitzSector1.piece37,RitzSector1.piece38,RitzSector1.piece39,RitzSector1.piece40,RitzSector1.piece41,RitzSector1.piece42,RitzSector1.piece43,RitzSector1.piece44,RitzSector1.piece45,RitzSector1.piece46,RitzSector1.piece47,RitzSector1.piece48,RitzSector1.piece49,RitzSector1.piece50,RitzSector1.piece51,RitzSector1.piece52,RitzSector1.piece53,RitzSector1.piece54,RitzSector1.piece55,RitzSector1.piece56,RitzSector1.piece57,RitzSector1.piece58,RitzSector1.piece59,RitzSector1.piece60,RitzSector1.piece61,RitzSector1.piece62,RitzSector1.piece63,List.all_append,check1_0,check1_1,check1_2,check1_3,check1_4,check1_5,check1_6,check1_7,check1_8,check1_9,check1_10,check1_11,check1_12,check1_13,check1_14,check1_15,check1_16,check1_17,check1_18,check1_19,check1_20,check1_21,check1_22,check1_23,check1_24,check1_25,check1_26,check1_27,check1_28,check1_29,check1_30,check1_31,check1_32,check1_33,check1_34,check1_35,check1_36,check1_37,check1_38,check1_39,check1_40,check1_41,check1_42,check1_43,check1_44,check1_45,check1_46,check1_47,check1_48,check1_49,check1_50,check1_51,check1_52,check1_53,check1_54,check1_55,check1_56,check1_57,check1_58,check1_59,check1_60,check1_61,check1_62,check1_63,Bool.true_and]

theorem nominal_row_bounds (odd : Bool) (i : Fin 4096) :
    let a := nominalRow odd i.val
    |ritzNominal a.b| ≤ 1/20 ∧ 0.65 ≤ ritzNominal a.w ∧ ritzNominal a.w ≤ 1 ∧
    |ritzNominal a.x| ≤ 1/100 ∧ |ritzNominal a.y| ≤ 1/100 := by
  intro a
  have H : rowCheck a = true := by
    cases odd with
    | false =>
      apply List.all_eq_true.mp rowChecks0
      rw [RitzSector0.allSamples]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
    | true =>
      apply List.all_eq_true.mp rowChecks1
      rw [RitzSector1.allSamples]
      exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have Q : 20 * |a.b| ≤ ritzBase ∧ 65 * ritzBase ≤ 100 * a.w ∧ a.w ≤ ritzBase ∧
    100 * |a.x| ≤ ritzBase ∧ 100 * |a.y| ≤ ritzBase := of_decide_eq_true H
  have hp : (0:ℝ) < ritzBase := by norm_num [ritzBase]
  obtain ⟨bb,w0,w1,xx,yy⟩ := Q
  have B : 20 * |(a.b:ℝ)| ≤ (ritzBase:ℝ) := by exact_mod_cast bb
  have S : 65 * (ritzBase:ℝ) ≤ 100 * (a.w:ℝ) := by exact_mod_cast w0
  have T : (a.w:ℝ) ≤ (ritzBase:ℝ) := by exact_mod_cast w1
  have X : 100 * |(a.x:ℝ)| ≤ (ritzBase:ℝ) := by exact_mod_cast xx
  have Y : 100 * |(a.y:ℝ)| ≤ (ritzBase:ℝ) := by exact_mod_cast yy
  simp only [ritzNominal,abs_div,abs_of_pos hp]
  exact ⟨(div_le_iff₀ hp).mpr (by linarith),(le_div_iff₀ hp).mpr (by linarith),
    (div_le_iff₀ hp).mpr (by linarith),(div_le_iff₀ hp).mpr (by linarith),(div_le_iff₀ hp).mpr (by linarith)⟩

end KS.Stability.RitzModeLedger