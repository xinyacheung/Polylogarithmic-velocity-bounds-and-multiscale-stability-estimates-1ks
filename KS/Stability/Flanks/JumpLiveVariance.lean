import KS.Stability.Flanks.JumpLiveAssembly
import KS.Stability.Flanks.JumpWindowVariance
namespace KS.Stability

theorem macro_flank_live_receiver_variance : MacroFlankLiveVariance :=
  macro_flank_live_variance_of_windows macro_flank_short_window_variance

end KS.Stability