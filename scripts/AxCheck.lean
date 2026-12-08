import Erdos30

/-!
# Headline Axiom Audit (`scripts/AxCheck.lean`)

Verifies that every headline theorem in `Erdos30` depends strictly on Lean's standard
classical axioms (`propext`, `Classical.choice`, `Quot.sound`) — zero `sorryAx`,
zero `Lean.ofReduceBool` / `Lean.trustCompiler`, and zero custom axioms.
-/

-- Classical Sidon API, upper bounds & constructions
#print axioms Erdos30.exists_isSidonIn_card_eq_max
#print axioms Erdos30.card_mul_card_sub_one_le
#print axioms Erdos30.window_ineq
#print axioms Erdos30.maxSidonSize_le_lindstrom
#print axioms Erdos30.maxSidonSize_le_sqrt_add_rpow_add_half
#print axioms Erdos30.prime_le_maxSidonSize
#print axioms Erdos30.prime_sub_one_le_maxSidonSize
#print axioms Erdos30.sqrt_div_two_le_maxSidonSize
#print axioms Erdos30.two_sided_on_ruzsa_sequence

-- Formal sliding-window barrier
#print axioms Erdos30.window_barrier_int
#print axioms Erdos30.window_barrier
#print axioms Erdos30.barrier_value_eq

-- Exact integer rational-rotation Delsarte certificate framework
#print axioms Erdos30.pyT_pd
#print axioms Erdos30.certG_pd
#print axioms Erdos30.delsarte_sidon_ineq
#print axioms Erdos30.certRHSFast_eq
#print axioms Erdos30.maxSidonSize_le_of_delsarte
#print axioms Erdos30.le_maxSidonSize_of_list

-- All 9 kernel-checked Delsarte upper bounds + 10 exact values + 2 formal barrier separations
#print axioms Erdos30.maxSidonSize_16
#print axioms Erdos30.maxSidonSize_17
#print axioms Erdos30.maxSidonSize_24
#print axioms Erdos30.maxSidonSize_30
#print axioms Erdos30.maxSidonSize_32
#print axioms Erdos30.maxSidonSize_42
#print axioms Erdos30.maxSidonSize_50
#print axioms Erdos30.maxSidonSize_54
#print axioms Erdos30.maxSidonSize_67
#print axioms Erdos30.maxSidonSize_81
#print axioms Erdos30.window_barrier_beaten_16
#print axioms Erdos30.window_barrier_beaten_81
