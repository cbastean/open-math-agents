import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2
import VerticalGrid

/-! Refutation of hypothesis H2 from the registered reduction in PR #47523. -/

namespace Erdos101Vertical

theorem refutes_H2 : ¬ OMA.R_Erdos101_erdos_101_R6_H2_R2.H2 :=
  not_quartic_sparsity

end Erdos101Vertical
