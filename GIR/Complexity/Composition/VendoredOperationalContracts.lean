import GIR.Complexity.Asymptotics.ScheduledVisitBounds
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DFSNative
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.DFSVisit
import OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseDFSResource
import OAI.Algorithms.SubexponentialSAT.BinaryArithmetic
import OAI.Algorithms.SubexponentialSAT.StackAdapter

/-! Audit exact upstream operational contracts, without postulating GIR as a
leaf implementation or identifying natural-number traces with Int runtime costs. -/
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse

#print axioms SparseBudgetProgram.searchCost_polynomial
#print axioms SparseBudgetProgram.commandCost_polynomial
#print axioms SparseBudgetProgram.program_execution_space
#print axioms DFSVisit.LeafContract
#print axioms DFSVisit.body_refinement
#print axioms DFSVisit.visitTime
#print axioms DFSNative.normalized_loop
#print axioms DFSNative.remaining_bytes_le
#print axioms SparseDFSResource.finishVisit_execution_space
#print axioms SparseDFSResource.finishVisit_boundary_space
#print axioms BinaryArithmetic.addRun_correct_and_cost
#print axioms BinaryArithmetic.mulRun_correct_and_cost
#print axioms StackAdapter.adapted_trace
#print axioms StackAdapter.compiled_execution
#print axioms BranchTree.choose_le_rpow_real
