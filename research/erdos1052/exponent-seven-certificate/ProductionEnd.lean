import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
import ShapeActual
import HotList128

/-! Convert a certificate for the complete sparse-window search into the exact
    assigned upper bound for the binary exponent. -/

namespace ProductionEnd

theorem exact_of_certificate
    (certificate : ShapeChecker.valid HotList128.window (fun _ => true) 41 FrontierChecker.root = true) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn hu he ha h16 _ _ _
  apply False.elim
  apply ShapeActual.impossible_of_checked_with (window:=HotList128.window)
    (passes:=fun _ => true) _ _ certificate hn hu he ha h16
  · intro lo hi d k y hd hk hlo hhi hg avoid pr hs
    apply ListRows.mem_window (lookup:=HotList128.lookup) ShapeCold.window_complete hd hk hlo hhi hs
    refine ⟨pr,hg,?_⟩
    simpa [FrontierChecker.locked,PrimeFilter.locked] using avoid
  · exact fun _ _ _ _ => rfl

end ProductionEnd
