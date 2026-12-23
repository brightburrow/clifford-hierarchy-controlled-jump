/-
  MainTheorems.lean
  Master Theorem Registry & Kernel Axiom Audit for:
    "Sharp Controlled-Jump Phase Transition and Linear Pauli Periodicity
     in the Qubit Clifford Hierarchy"
    (Resolving Open Problems 1 and 2 of Xu & Wang 2026, arXiv:2602.22201,
     and QIQCOP op_e432fc5ff73e63be)

  Zero Mathlib. Zero sorryAx. Zero Lean.ofReduceBool / Lean.trustCompiler.
-/

import AbstractHierarchy
import UnitriangularGroup
import DihedralUnbounded
import MahlerLinearC3
import HRT26_DividedPowers

namespace MainTheorems

-- ============================================================================
-- THEOREM 1: EXACT COLLAPSE AT m = 1  —  L(n, k, 1) = k + 1  (∀ k ≥ 2, ∀ n ≥ 1)
-- ============================================================================
#check @CliffordHierarchy.ControlledSystemCentral.controlled_collapse_m1
#print axioms CliffordHierarchy.ControlledSystemCentral.controlled_collapse_m1

-- ============================================================================
-- THEOREM 2: FINITE NILPOTENCY & STRICTLY LOWER-UNITRIANGULAR PERMUTATIONS IN C_∞
-- ============================================================================
#check @CliffordHierarchy.ascending_central_series_in_ch
#check @UnitriangularGroup.signed_unitri_in_hierarchy
#check @UnitriangularGroup.controlled_unitri_in_hierarchy
#print axioms CliffordHierarchy.ascending_central_series_in_ch
#print axioms UnitriangularGroup.signed_unitri_in_hierarchy
#print axioms UnitriangularGroup.controlled_unitri_in_hierarchy

-- ============================================================================
-- THEOREM 3: TENSOR-FACTOR DESCENT LEMMA (∀ r ≥ 2)
-- ============================================================================
#check @CliffordHierarchy.tensor_factor_descent
#print axioms CliffordHierarchy.tensor_factor_descent

-- ============================================================================
-- THEOREM 4: EXPLICIT DEPTH-3 DIHEDRAL FAMILY V_r — UNBOUNDED L(n, k, m) (∀ k ≥ 3, m ≥ 2)
-- ============================================================================
#check @DihedralUnbounded.matJ1_sq
#check @DihedralUnbounded.matJ2_sq
#check @DihedralUnbounded.dihedral_AB
#check @DihedralUnbounded.dihedral_BA_sq
#check @DihedralUnbounded.matB_pow2_eq_id_iff
#check @DihedralUnbounded.matB2_pow2_eq_id_iff
#print axioms DihedralUnbounded.dihedral_BA_sq
#print axioms DihedralUnbounded.matB_pow2_eq_id_iff
#print axioms DihedralUnbounded.matB2_pow2_eq_id_iff

-- ============================================================================
-- THEOREM 5: LINEAR PAULI PERIODICITY AT LEVEL 3  —  m_max(n, 3) = Ω(n) (∀ M ≥ 4)
-- ============================================================================
#check @MahlerLinearC3.lucas_mod2
#check @MahlerLinearC3.lucas_disjoint_sum
#check @MahlerLinearC3.mahler_integrate_lagged
#check @MahlerLinearC3.mahler_integrate_shifted
#check @MahlerLinearC3.mahler_product_disjoint
#check @MahlerLinearC3.evalMahler_periodic
#check @MahlerLinearC3.non_pauli_shift_at_pow2
#check @MahlerLinearC3.linear_qubit_bound
#check @MahlerLinearC3.mahler_linear_chain_valid
#print axioms MahlerLinearC3.lucas_mod2
#print axioms MahlerLinearC3.mahler_product_disjoint
#print axioms MahlerLinearC3.non_pauli_shift_at_pow2
#print axioms MahlerLinearC3.linear_qubit_bound
#print axioms MahlerLinearC3.mahler_linear_chain_valid

-- ============================================================================
-- THEOREM 6: HRT26 DIVIDED-POWER PERIODICITY CERTIFICATION (k = 1..20)
-- ============================================================================
#check @HRT26_DividedPowers.hrt26_m_exact_k1_to_20
#print axioms HRT26_DividedPowers.hrt26_m_exact_k1_to_20

end MainTheorems
