import GIR.SAT.Sparsification.Bridge
import GIR.SAT.Sparsification.Density
import GIR.SAT.Sparsification.VisitTransfer
import GIR.SAT.Sparsification.ReachableWidth

open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

#print axioms rawCount_normalize
#print axioms SparseCountProgram.mass_step
#print axioms SparseCountProgram.total_eq_count_of_finished
#print axioms SparseCountProgram.exists_normalized_finished_visit_bound
#print axioms SparseCountProgram.pending_length_le_literalMass
#print axioms SparseCountProgram.total_binary_length_le
#print axioms SparseCountProgram.Descendant.widthAtMost
#print axioms SparseBudget.leaf_occurrences_le_power
#print axioms SparseBudget.chooseForSigma_sharp
#print axioms SparseBudget.chooseForSigma_reciprocal
