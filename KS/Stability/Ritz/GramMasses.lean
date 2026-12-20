import KS.Stability.Ritz.GramPrice
namespace KS.Stability.RitzGram
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem m_y : allMass .y = 4325718766734195452211141 ∧ highMass .y = 57780052146881058837 := by constructor <;> decide +kernel
theorem m_t : allMass .t = 4858429779835768726131787 ∧ highMass .t = 16266159004145790792 := by constructor <;> decide +kernel
theorem m_q : allMass .q = 12409760621876764081915765 ∧ highMass .q = 161452127795127722961 := by constructor <;> decide +kernel
theorem m_v : allMass .v = 10481554345489339885161933 ∧ highMass .v = 372988513926182451424 := by constructor <;> decide +kernel

end KS.Stability.RitzGram
