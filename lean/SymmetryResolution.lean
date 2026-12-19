import StaticProjection
import BaseOrdering
import Lift
import Counting
import LowerBoundA
import UpperMoves
import UpperSim
import UpperPads
import LocalMoves
import UpperLocal
import UpperRep
import BaseSim
import SeparationA
import SwapFamily
import SwapLower
import SwapUpper
import SwapSim

/-! Audit trail: axioms of the main completed results. -/

-- Theorem 1, family A: closed adjacent local separation, every s ≥ 2.
#print axioms OneMore.separationA
#print axioms OneMore.separationA_asymptotic
#print axioms OneMore.upperA
#print axioms OneMore.upperA_raw
#print axioms OneMore.length_faList
#print axioms OneMore.length_varList
-- Family S versus positive local permutations. OneNegation.lean extends the lower bound to one reversal.
#print axioms OneMore.separationS
#print axioms OneMore.separationS_asymptotic
#print axioms OneMore.upperS
#print axioms OneMore.upperS_raw
#print axioms OneMore.lowerS
#print axioms OneMore.stableS
#print axioms OneMore.swP_aut
-- Theorem 1, hard side.
#print axioms OneMore.lowerA
#print axioms OneMore.lowerA_raw
-- Ingredients.
#print axioms OneMore.stableA
#print axioms OneMore.baseF_avoid
#print axioms OneMore.extendB
#print axioms StaticProjection.mass_funs
-- Upper-bound ingredients (positive global moves, even s and s = 3).
#print axioms OneMore.rot_allow
#print axioms OneMore.rot_aut
#print axioms OneMore.one_rep2
#print axioms OneMore.one_rep3
#print axioms OneMore.input_data
