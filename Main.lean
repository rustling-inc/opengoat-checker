import Mathlib
import PEqualNP.Defs.Encodings
import PEqualNP.Defs.Base

theorem OG.Sf9b3a097f6516de49d3586dbc48a705b : open PEqualNP.Library.Encodings in encGraph (GraphCode.mk 3 [(0, 1), (1, 2), (0, 2)]) ∈ HAMCYCLE := by
  let G := PEqualNP.Library.Encodings.GraphCode.mk 3 [(0,1),(1,2),(0,2)]
  have a : G.toSimpleGraph.Adj (0 : Fin 3) (1 : Fin 3) := by
    rw [PEqualNP.Library.Encodings.GraphCode.toSimpleGraph,SimpleGraph.fromRel_adj]
    unfold G; decide
  have b : G.toSimpleGraph.Adj (1 : Fin 3) (2 : Fin 3) := by
    rw [PEqualNP.Library.Encodings.GraphCode.toSimpleGraph,SimpleGraph.fromRel_adj]
    unfold G; decide
  have c : G.toSimpleGraph.Adj (2 : Fin 3) (0 : Fin 3) := by
    rw [PEqualNP.Library.Encodings.GraphCode.toSimpleGraph,SimpleGraph.fromRel_adj]
    unfold G; decide
  refine ⟨G,⟨(0 : Fin 3),.cons a (.cons b (.cons c .nil)),?_⟩,rfl⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq,
    SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length,SimpleGraph.Walk.isPath_def]
  simp [G,SimpleGraph.Walk.tail]
  change ([1,2,0] : List (Fin 3)).Nodup
  decide
