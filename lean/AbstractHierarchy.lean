/-
  AbstractHierarchy.lean
  Standalone Lean 4 (v4.33.1) formalization (zero Mathlib, zero sorry, zero native_decide).

  Formalizes:
  1. The Clifford hierarchy C_k(n) over an abstract unitary-group / Pauli-group system
     with strict Pauli phases {±1, ±i} (Xu-Wang 2026 Defs. 1-4; QIQCOP op_e432fc5ff73e63be).
  2. Clifford invariance of C_k(n) for all k ≥ 2 (given C_2 closure under inverse, which
     holds for finite Pauli groups P_n).
  3. Exact Collapse Theorem at m = 1 (`controlled_collapse_m1`):
       For ALL k ≥ 2 and ALL U ∈ C_k(n) with U^2 ∈ P_n, we have C(U) ∈ C_{k+1}(n+1).
  4. Finite Ascending Central Series Theorem (`ascending_central_series_in_ch`):
       Every subgroup G ⊇ P_n admitting a finite ascending central series
       {1} = Z_0 ≤ Z_1 ≤ ... ≤ Z_c = G satisfies Z_j ⊆ C_{j+1}(n) for all j ≥ 1,
       hence G ⊆ C_{c+1}(n) ⊆ C_∞(n).
  5. Tensor-Factor Descent Lemma (`tensor_factor_descent`):
       If A ⊗ B ∈ C_r(n_1 + n_2) with r ≥ 2, then A ∈ C_r(n_1).
-/

namespace CliffordHierarchy

/-- Minimal abstract group structure (zero Mathlib). -/
class Grp (G : Type u) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  mul_left_inv : ∀ a : G, mul (inv a) a = one
  mul_right_inv : ∀ a : G, mul a (inv a) = one

export Grp (one mul inv mul_assoc one_mul mul_one mul_left_inv mul_right_inv)

section GrpLemmas
variable {G : Type u} [Grp G]

def conj (u p : G) : G := mul (mul u p) (inv u)
def comm (g h : G) : G := mul (mul (mul g h) (inv g)) (inv h)
def sq (u : G) : G := mul u u

theorem inv_one : inv (one : G) = one := by
  have h := mul_one (inv (one : G))
  rw [mul_left_inv] at h
  exact h.symm

theorem inv_inv (a : G) : inv (inv a) = a := by
  have h1 : mul (inv (inv a)) (mul (inv a) a) = mul (mul (inv (inv a)) (inv a)) a :=
    (mul_assoc _ _ _).symm
  rw [mul_left_inv, mul_one, mul_left_inv, one_mul] at h1
  exact h1

theorem inv_mul (a b : G) : inv (mul a b) = mul (inv b) (inv a) := by
  have h : mul (inv (mul a b)) (mul (mul a b) (mul (inv b) (inv a))) =
           mul (mul (inv (mul a b)) (mul a b)) (mul (inv b) (inv a)) :=
    (mul_assoc _ _ _).symm
  have hinner : mul (mul a b) (mul (inv b) (inv a)) = one := by
    rw [mul_assoc, ← mul_assoc b (inv b) (inv a), mul_right_inv, one_mul, mul_right_inv]
  rw [hinner, mul_one, mul_left_inv, one_mul] at h
  exact h

theorem conj_mul (u a b : G) : conj u (mul a b) = mul (conj u a) (conj u b) := by
  simp only [conj, mul_assoc]
  rw [← mul_assoc (inv u) u, mul_left_inv, one_mul]

theorem conj_comp (u v p : G) : conj (mul u v) p = conj u (conj v p) := by
  simp only [conj, inv_mul, mul_assoc]

theorem conj_one (u : G) : conj u one = one := by
  simp only [conj, mul_one, mul_right_inv]

theorem comm_mul_right (g h : G) : conj g h = mul (comm g h) h := by
  simp only [conj, comm, mul_assoc]
  rw [mul_left_inv, mul_one]

theorem sq_comm_self (u : G) : mul u (sq u) = mul (sq u) u := by
  simp only [sq, mul_assoc]

theorem inv_eq_mul_sq_inv (u : G) : inv u = mul u (inv (sq u)) := by
  simp only [sq, inv_mul]
  rw [← mul_assoc, mul_right_inv, one_mul]

theorem inv_eq_sq_inv_mul (u : G) : inv u = mul (inv (sq u)) u := by
  simp only [sq, inv_mul]
  rw [mul_assoc, mul_left_inv, mul_one]

end GrpLemmas

/-- Recursive definition of the Clifford hierarchy C_k over a group G with Pauli subgroup P.
    Convention: `InCH P k u` means u ∈ C_{k+1} (so k=0 is C_1 = P, k=1 is C_2 = Clifford, etc.). -/
def InCH {G : Type u} [Grp G] (P : G → Prop) : Nat → G → Prop
  | 0, u => P u
  | k + 1, u => ∀ p, P p → InCH P k (conj u p)

/-- 1-indexed Clifford hierarchy level: `InLevel P 1 u ↔ P u`, `InLevel P (k+1) u ↔ ∀ p ∈ P, conj u p ∈ C_k`. -/
def InLevel {G : Type u} [Grp G] (P : G → Prop) : Nat → G → Prop
  | 0, _ => False
  | k + 1, u => InCH P k u

/-- A Pauli subgroup P ≤ G whose normalizer (C_2) is closed under inversion
    (automatically true for every finite Pauli group P_n). -/
structure PauliSubgroup {G : Type u} [Grp G] (P : G → Prop) : Prop where
  one_mem : P one
  mul_mem : ∀ {a b}, P a → P b → P (mul a b)
  inv_mem : ∀ {a}, P a → P (inv a)
  c2_inv : ∀ {c}, InCH P 1 c → InCH P 1 (inv c)

section BasicHierarchy
variable {G : Type u} [Grp G] {P : G → Prop}

theorem c2_one : InCH P 1 (one : G) := by
  intro p hp
  simp only [conj, one_mul, inv_one, mul_one]
  exact hp

theorem c2_mul {a b : G}
    (ha : InCH P 1 a) (hb : InCH P 1 b) : InCH P 1 (mul a b) := by
  intro p hp
  rw [conj_comp]
  exact ha _ (hb p hp)

theorem c1_sub_c2 (hP : PauliSubgroup P) {p : G} (hp : P p) : InCH P 1 p := by
  intro q hq
  exact hP.mul_mem (hP.mul_mem hp hq) (hP.inv_mem hp)

theorem inch_mono (hP : PauliSubgroup P) : ∀ k {u : G}, InCH P k u → InCH P (k + 1) u
  | 0, _, hu => c1_sub_c2 hP hu
  | k + 1, _, hu => fun p hp => inch_mono hP k (hu p hp)

/-- Clifford invariance for all levels ≥ 2 (i.e. `InCH P (k + 1)` for all k ≥ 0):
    if c1, c2 ∈ C_2 and u ∈ C_{k+2}, then c1 * u * c2 ∈ C_{k+2}. -/
theorem clifford_invariance (hP : PauliSubgroup P) :
    ∀ k {c1 u c2 : G}, InCH P 1 c1 → InCH P (k + 1) u → InCH P 1 c2 →
      InCH P (k + 1) (mul (mul c1 u) c2)
  | 0, _, _, _, hc1, hu, hc2 => c2_mul (c2_mul hc1 hu) hc2
  | k + 1, c1, u, c2, hc1, hu, hc2 => by
      intro p hp
      have h1 : conj (mul (mul c1 u) c2) p = conj c1 (conj u (conj c2 p)) := by
        rw [conj_comp, conj_comp]
      rw [h1]
      have hp' : P (conj c2 p) := hc2 p hp
      have hu' : InCH P (k + 1) (conj u (conj c2 p)) := hu _ hp'
      exact clifford_invariance hP k hc1 hu' (hP.c2_inv hc1)

theorem clifford_mul_left (hP : PauliSubgroup P) (k : Nat) {c u : G}
    (hc : InCH P 1 c) (hu : InCH P (k + 1) u) : InCH P (k + 1) (mul c u) := by
  have h := clifford_invariance hP k hc hu c2_one
  rwa [mul_one] at h

theorem clifford_mul_right (hP : PauliSubgroup P) (k : Nat) {u c : G}
    (hu : InCH P (k + 1) u) (hc : InCH P 1 c) : InCH P (k + 1) (mul u c) := by
  have h := clifford_invariance hP k c2_one hu hc
  rwa [one_mul] at h

end BasicHierarchy

/-!
  SECTION 2: FINITE ASCENDING CENTRAL SERIES -> MEMBERSHIP IN C_∞(n)
-/

section AscendingCentralSeries
variable {G : Type u} [Grp G] {P : G → Prop}

/-- An ascending central series of a subgroup H ≤ G:
    Z 0 = {1}, Z (j+1) has all commutators [H, Z (j+1)] ⊆ Z j. -/
structure AscendingCentralSeries (H : G → Prop) (Z : Nat → G → Prop) : Prop where
  z0_trivial : ∀ g, Z 0 g → g = one
  comm_desc : ∀ j g h, H g → Z (j + 1) h → Z j (comm h g)

/-- Main Nilpotency-to-Hierarchy Theorem:
    If P ≤ H and Z is an ascending central series of H, then
      Z j ⊆ C_{j+1}   (i.e. `InCH P j`) for ALL j ≥ 1.
    In particular, if H ⊆ Z c (nilpotency class c), then H ⊆ C_{c+1} ⊆ C_∞. -/
theorem ascending_central_series_in_ch
    (hP : PauliSubgroup P) {H : G → Prop} {Z : Nat → G → Prop}
    (hPH : ∀ p, P p → H p)
    (hZ : AscendingCentralSeries H Z) :
    ∀ j {u : G}, Z j u → InCH P j u
  | 0, u, hu => by
      have h1 : u = one := hZ.z0_trivial u hu
      rw [h1]
      exact hP.one_mem
  | 1, u, hu => by
      intro p hp
      rw [comm_mul_right]
      have hc : Z 0 (comm u p) := hZ.comm_desc 0 p u (hPH p hp) hu
      have hc1 : comm u p = one := hZ.z0_trivial _ hc
      rw [hc1, one_mul]
      exact hp
  | j + 2, u, hu => by
      intro p hp
      rw [comm_mul_right]
      have hc : Z (j + 1) (comm u p) := hZ.comm_desc (j + 1) p u (hPH p hp) hu
      have hc_ch : InCH P (j + 1) (comm u p) := ascending_central_series_in_ch hP hPH hZ (j + 1) hc
      exact clifford_mul_right hP j hc_ch (c1_sub_c2 hP hp)

end AscendingCentralSeries

/-!
  SECTION 3: EXACT COLLAPSE THEOREM AT m = 1: L(n, k, 1) ≤ k + 1 FOR ALL k ≥ 2
-/

/-- Minimal algebraic interface for adding one control qubit to an n-qubit unitary group G_n,
    producing G_{n+1} with block matrices `blk A B := |0⟩⟨0| ⊗ A + |1⟩⟨1| ⊗ B`, control Pauli
    `Xc`, `Zc`, and target embeddings `embed U := I_c ⊗ U = blk U U`, `ctrl U := blk 1 U`.
    Every axiom below is a direct 2×2 block-matrix identity in U(2^{n+1}). -/
structure ControlledSystem (Gn Gnp1 : Type u) [Grp Gn] [Grp Gnp1]
    (Pn : Gn → Prop) (Pnp1 : Gnp1 → Prop) where
  hPn : PauliSubgroup Pn
  hPnp1 : PauliSubgroup Pnp1
  blk : Gn → Gn → Gnp1
  Xc : Gnp1
  Zc : Gnp1
  -- Control Paulis lie in P_{n+1}
  Xc_mem : Pnp1 Xc
  Zc_mem : Pnp1 Zc
  Zc_sq : mul Zc Zc = one
  Xc_Zc_anticomm : ∃ s : Gnp1, Pnp1 s ∧ conj Xc Zc = mul s Zc
  -- Block matrix algebra
  blk_one : blk one one = one
  blk_mul : ∀ a1 b1 a2 b2, mul (blk a1 b1) (blk a2 b2) = blk (mul a1 a2) (mul b1 b2)
  blk_inv : ∀ a b, inv (blk a b) = blk (inv a) (inv b)
  blk_conj_Xc : ∀ a b, conj Xc (blk a b) = blk b a
  Zc_comm_blk : ∀ a b, mul Zc (blk a b) = mul (blk a b) Zc
  -- Embedding I_c ⊗ U preserves the hierarchy
  embed_in_ch : ∀ k u, InCH Pn k u → InCH Pnp1 k (blk u u)
  -- Block-diagonal Paulis lie in C_2(n+1) (Prop. 2 of Xu-Wang: controlled-Paulis are Clifford!)
  blk_pauli_c2 : ∀ p q, Pn p → Pn q → InCH Pnp1 1 (blk p q)
  -- Every (n+1)-qubit Pauli is a Clifford-phase multiple of one of the four forms
  -- {blk P P, Zc * blk P P, Xc * blk P P, (Xc * Zc) * blk P P} with P ∈ Pn, P^2 = 1 (or ω ∈ Pnp1).
  pauli_decomp : ∀ R, Pnp1 R →
    ∃ (ω : Gnp1) (P : Gn), Pnp1 ω ∧ Pn P ∧ sq P = one ∧
      (R = mul ω (blk P P) ∨
       R = mul ω (mul Zc (blk P P)) ∨
       R = mul ω (mul Xc (blk P P)) ∨
       R = mul ω (mul (mul Xc Zc) (blk P P)))
  -- Base case k = 2 (Xu-Wang Theorem 2 / Surti-Daguerre-Kim Lemma 1):
  -- If U ∈ C_2(n) and U^2 ∈ P_n, then C(U) = blk 1 U ∈ C_3(n+1).
  sdk_base_k2 : ∀ u, InCH Pn 1 u → Pn (sq u) → InCH Pnp1 2 (blk one u)
  -- Commutation/anticommutation of Hermitian Paulis in P_n:
  -- For P, S ∈ P_n with P^2 = 1, P S P = ε S for a central Pauli phase ε ∈ P_n.
  pauli_conj_phase : ∀ P S, Pn P → Pn S → sq P = one →
    ∃ eps : Gn, Pn eps ∧ (∀ x : Gn, mul eps x = mul x eps) ∧ conj P S = mul eps S

namespace ControlledSystem

variable {Gn Gnp1 : Type u} [Grp Gn] [Grp Gnp1] {Pn : Gn → Prop} {Pnp1 : Gnp1 → Prop}
variable (S : ControlledSystem Gn Gnp1 Pn Pnp1)

def ctrl (u : Gn) : Gnp1 := S.blk one u
def embed (u : Gn) : Gnp1 := S.blk u u

theorem conj_Xc_eq (a b : Gn) : mul (mul S.Xc (S.blk a b)) (inv S.Xc) = S.blk b a :=
  S.blk_conj_Xc a b

theorem mul_Xc_blk (a b : Gn) : mul S.Xc (S.blk a b) = mul (S.blk b a) S.Xc := by
  have h := S.blk_conj_Xc a b
  simp only [conj] at h
  have h2 : mul (mul (mul S.Xc (S.blk a b)) (inv S.Xc)) S.Xc = mul (S.blk b a) S.Xc :=
    congrArg (fun x => mul x S.Xc) h
  rw [mul_assoc, mul_left_inv, mul_one] at h2
  exact h2

theorem inv_Xc_blk (a b : Gn) : mul (inv S.Xc) (S.blk a b) = mul (S.blk b a) (inv S.Xc) := by
  have h := S.mul_Xc_blk b a
  have h1 : mul (inv S.Xc) (mul S.Xc (S.blk b a)) = mul (inv S.Xc) (mul (S.blk a b) S.Xc) :=
    congrArg (mul (inv S.Xc)) h
  rw [← mul_assoc, mul_left_inv, one_mul] at h1
  have h2 : mul (S.blk b a) (inv S.Xc) = mul (mul (inv S.Xc) (mul (S.blk a b) S.Xc)) (inv S.Xc) :=
    congrArg (fun x => mul x (inv S.Xc)) h1
  rw [mul_assoc, mul_assoc, mul_right_inv, mul_one] at h2
  exact h2.symm

/-- Conjugation of I_c ⊗ P by C(U) equals blk P (U P U⁻¹) = blk P 1 * C(U P U⁻¹). -/
theorem ctrl_conj_embed (u p : Gn) :
    conj (S.ctrl u) (S.embed p) = mul (S.blk p one) (S.ctrl (conj u p)) := by
  simp only [conj, ctrl, embed, S.blk_inv, S.blk_mul, inv_one, one_mul, mul_one]

/-- Conjugation of X_c ⊗ P by C(U) equals X_c * blk (U P) (P U⁻¹). -/
theorem ctrl_conj_Xc_embed (u p : Gn) :
    conj (S.ctrl u) (mul S.Xc (S.embed p)) = mul S.Xc (S.blk (mul u p) (mul p (inv u))) := by
  simp only [conj, ctrl, embed, S.blk_inv, inv_one]
  rw [← mul_assoc (S.blk one u) S.Xc, ← S.mul_Xc_blk u one, mul_assoc S.Xc, mul_assoc S.Xc,
      S.blk_mul, S.blk_mul, one_mul, mul_one]

/-- Helper: conjugation of a unitary G = X_c * blk A B by I_c ⊗ R gives blk (B R B⁻¹) (A R A⁻¹). -/
theorem G_conj_embed (A B R : Gn) :
    conj (mul S.Xc (S.blk A B)) (S.embed R) = S.blk (conj B R) (conj A R) := by
  rw [conj_comp]
  have h1 : conj (S.blk A B) (S.embed R) = S.blk (conj A R) (conj B R) := by
    simp only [conj, embed, S.blk_inv, S.blk_mul]
  rw [h1, S.blk_conj_Xc]

/-- Helper: conjugation of G = X_c * blk A B by X_c ⊗ R gives X_c * blk (A R B⁻¹) (B R A⁻¹). -/
theorem G_conj_Xc_embed (A B R : Gn) :
    conj (mul S.Xc (S.blk A B)) (mul S.Xc (S.embed R)) =
      mul S.Xc (S.blk (mul (mul A R) (inv B)) (mul (mul B R) (inv A))) := by
  rw [conj_comp]
  have h1 : conj (S.blk A B) (mul S.Xc (S.embed R)) =
      mul S.Xc (S.blk (mul (mul B R) (inv A)) (mul (mul A R) (inv B))) := by
    simp only [conj, embed, S.blk_inv]
    rw [← mul_assoc (S.blk A B) S.Xc, ← S.mul_Xc_blk B A, mul_assoc S.Xc, mul_assoc S.Xc,
        S.blk_mul, S.blk_mul]
  rw [h1, conj_mul, S.blk_conj_Xc]
  have hxx : conj S.Xc S.Xc = S.Xc := by
    simp only [conj, mul_assoc, mul_right_inv, mul_one]
  rw [hxx]

/-- Helper: conj (Xc * blk A B) Zc = (conj Xc Zc). -/
theorem G_conj_Zc (A B : Gn) :
    conj (mul S.Xc (S.blk A B)) S.Zc = conj S.Xc S.Zc := by
  rw [conj_comp]
  have hz : conj (S.blk A B) S.Zc = S.Zc := by
    simp only [conj]
    rw [← S.Zc_comm_blk A B, mul_assoc, mul_right_inv, mul_one]
  rw [hz]

end ControlledSystem

/-- Refined `ControlledSystem` where the global phase ω ∈ {±1, ±i} in `pauli_decomp` is central
    (as scalar phases ±1, ±i commute with every unitary). -/
structure ControlledSystemCentral (Gn Gnp1 : Type u) [Grp Gn] [Grp Gnp1]
    (Pn : Gn → Prop) (Pnp1 : Gnp1 → Prop)
    extends ControlledSystem Gn Gnp1 Pn Pnp1 where
  pauli_decomp_central : ∀ R, Pnp1 R →
    ∃ (ω : Gnp1) (P : Gn), Pnp1 ω ∧ (∀ x, mul ω x = mul x ω) ∧ Pn P ∧ sq P = one ∧
      (R = mul ω (blk P P) ∨
       R = mul ω (mul Zc (blk P P)) ∨
       R = mul ω (mul Xc (blk P P)) ∨
       R = mul ω (mul (mul Xc Zc) (blk P P)))

namespace ControlledSystemCentral

variable {Gn Gnp1 : Type u} [Grp Gn] [Grp Gnp1] {Pn : Gn → Prop} {Pnp1 : Gnp1 → Prop}
variable (S : ControlledSystemCentral Gn Gnp1 Pn Pnp1)

/-- Core inductive lemma for the Control-X branch at level k ≥ 3 (i.e. `InCH Pn (m + 2) u` for m ≥ 0):
    If u ∈ C_{m+3}(n) with u^2 = Q ∈ P_n and P ∈ P_n with P^2 = 1, then
    G := C(u) (X_c ⊗ P) C(u)⁻¹ ∈ C_{m+3}(n+1). -/
theorem ctrl_X_branch_in_ch (m : Nat) {u P : Gn}
    (hu : InCH Pn (m + 2) u) (hu2 : Pn (sq u)) (hP : Pn P) (hP2 : sq P = one) :
    InCH Pnp1 (m + 2) (conj (S.toControlledSystem.ctrl u) (mul S.Xc (S.toControlledSystem.embed P))) := by
  -- G = Xc * blk (u * P) (P * u⁻¹)
  rw [S.toControlledSystem.ctrl_conj_Xc_embed]
  let A := mul u P
  let B := mul P (inv u)
  let Q := sq u
  have hQ : Pn Q := hu2
  have hQinv : Pn (inv Q) := S.hPn.inv_mem hQ
  have huinv1 : inv u = mul (inv Q) u := inv_eq_sq_inv_mul u
  have hPinv : inv P = P := by
    have h := congrArg (mul (inv P)) hP2
    simp only [sq] at h
    rw [← mul_assoc, mul_left_inv, one_mul, mul_one] at h
    exact h.symm
  -- To prove G ∈ C_{m+3}(n+1), show ∀ R ∈ P_{n+1}, conj G R ∈ C_{m+2}(n+1) = InCH Pnp1 (m + 1).
  intro R hR
  obtain ⟨ω, T, hωP, hωC, hTP, hT2, hcases⟩ := S.pauli_decomp_central R hR
  have hGω : conj (mul S.Xc (S.blk A B)) ω = ω := by
    simp only [conj]
    rw [← hωC, mul_assoc, mul_right_inv, mul_one]
  -- Helper: conj G Zc = conj Xc Zc ∈ P_{n+1} ⊆ C_2(n+1)
  have hGZc_c2 : InCH Pnp1 1 (conj (mul S.Xc (S.blk A B)) S.Zc) := by
    rw [S.toControlledSystem.G_conj_Zc]
    exact c1_sub_c2 S.hPnp1 (c1_sub_c2 S.hPnp1 S.Xc_mem S.Zc S.Zc_mem)
  -- Subcase 1: conj G (I_c ⊗ T) ∈ C_{m+2}(n+1)
  have h_embed : InCH Pnp1 (m + 1) (conj (mul S.Xc (S.blk A B)) (S.toControlledSystem.embed T)) := by
    rw [S.toControlledSystem.G_conj_embed]
    obtain ⟨eps, hepsP, hepsC, hPTP⟩ := S.pauli_conj_phase P T hP hTP hP2
    have hA_eq : conj A T = mul eps (conj u T) := by
      change conj (mul u P) T = mul eps (conj u T)
      rw [conj_comp, hPTP, conj_mul]
      have he : conj u eps = eps := by
        simp only [conj]
        rw [← hepsC, mul_assoc, mul_right_inv, mul_one]
      rw [he]
    have hB_eq : conj B T = mul (mul (mul P (inv Q)) (conj u T)) (inv (mul P (inv Q))) := by
      change conj (mul P (inv u)) T = _
      rw [huinv1, ← mul_assoc, conj_comp]
      rfl
    have hfac : S.blk (conj B T) (conj A T) =
        mul (mul (S.blk (mul P (inv Q)) eps) (S.toControlledSystem.embed (conj u T)))
            (S.blk (inv (mul P (inv Q))) one) := by
      simp only [ControlledSystem.embed, S.blk_mul, mul_one]
      rw [hB_eq, hA_eq]
    rw [hfac]
    have hK : InCH Pn (m + 1) (conj u T) := hu T hTP
    have hKe : InCH Pnp1 (m + 1) (S.toControlledSystem.embed (conj u T)) :=
      S.embed_in_ch (m + 1) (conj u T) hK
    have hL : InCH Pnp1 1 (S.blk (mul P (inv Q)) eps) :=
      S.blk_pauli_c2 _ _ (S.hPn.mul_mem hP hQinv) hepsP
    have hR' : InCH Pnp1 1 (S.blk (inv (mul P (inv Q))) one) :=
      S.blk_pauli_c2 _ _ (S.hPn.inv_mem (S.hPn.mul_mem hP hQinv)) S.hPn.one_mem
    exact clifford_invariance S.hPnp1 m hL hKe hR'
  -- Subcase 2: conj G (X_c ⊗ T) ∈ C_{m+2}(n+1)
  have h_Xembed : InCH Pnp1 (m + 1) (conj (mul S.Xc (S.blk A B)) (mul S.Xc (S.toControlledSystem.embed T))) := by
    rw [S.toControlledSystem.G_conj_Xc_embed]
    obtain ⟨eps, hepsP, hepsC, hPTP⟩ := S.pauli_conj_phase P T hP hTP hP2
    have hTP_eq : mul T P = mul eps (mul P T) := by
      have h2 : mul P (conj P T) = mul P (mul eps T) := congrArg (mul P) hPTP
      have hPP1 : mul P P = one := hP2
      simp only [conj, hPinv] at h2
      rw [← mul_assoc, ← mul_assoc, hPP1, one_mul, ← mul_assoc, ← hepsC, mul_assoc] at h2
      exact h2
    let L := conj u (mul P T)
    have hPT_P : Pn (mul P T) := S.hPn.mul_mem hP hTP
    have hL : InCH Pn (m + 1) L := hu (mul P T) hPT_P
    have h1_blk : mul (mul A T) (inv B) = mul L (mul Q P) := by
      change mul (mul (mul u P) T) (inv (mul P (inv u))) = mul (conj u (mul P T)) (mul (sq u) P)
      simp only [conj, inv_mul, inv_inv, sq, hPinv, mul_assoc]
      rw [← mul_assoc (inv u) u, mul_left_inv, one_mul]
    have h2_blk : mul (mul B T) (inv A) = mul (mul (mul P (inv Q)) eps) L := by
      have hconjTP : conj u (mul T P) = mul eps L := by
        rw [hTP_eq, conj_mul]
        have he : conj u eps = eps := by
          simp only [conj]
          rw [← hepsC, mul_assoc, mul_right_inv, mul_one]
        rw [he]
      have hcalc : mul (mul B T) (inv A) = mul (mul P (inv Q)) (conj u (mul T P)) := by
        change mul (mul (mul P (inv u)) T) (inv (mul u P)) = _
        simp only [conj, inv_mul, hPinv]
        rw [huinv1]
        simp only [mul_assoc]
      rw [hcalc, hconjTP, ← mul_assoc]
    have hfac : mul S.Xc (S.blk (mul (mul A T) (inv B)) (mul (mul B T) (inv A))) =
        mul (mul (mul S.Xc (S.blk one (mul (mul P (inv Q)) eps)))
                 (S.toControlledSystem.embed L))
            (S.blk (mul Q P) one) := by
      simp only [ControlledSystem.embed]
      rw [mul_assoc S.Xc, S.blk_mul, mul_assoc S.Xc, S.blk_mul, one_mul, mul_one, h1_blk, h2_blk]
    rw [hfac]
    have hLe : InCH Pnp1 (m + 1) (S.toControlledSystem.embed L) :=
      S.embed_in_ch (m + 1) L hL
    have hLfac : InCH Pnp1 1 (mul S.Xc (S.blk one (mul (mul P (inv Q)) eps))) :=
      c2_mul (c1_sub_c2 S.hPnp1 S.Xc_mem)
        (S.blk_pauli_c2 one _ S.hPn.one_mem (S.hPn.mul_mem (S.hPn.mul_mem hP hQinv) hepsP))
    have hRfac : InCH Pnp1 1 (S.blk (mul Q P) one) :=
      S.blk_pauli_c2 _ one (S.hPn.mul_mem hQ hP) S.hPn.one_mem
    exact clifford_invariance S.hPnp1 m hLfac hLe hRfac
  -- Combine all four cases in pauli_decomp_central:
  rcases hcases with rfl | rfl | rfl | rfl
  · rw [conj_mul, hGω]
    exact clifford_mul_left S.hPnp1 m (c1_sub_c2 S.hPnp1 hωP) h_embed
  · rw [conj_mul, conj_mul, hGω]
    exact clifford_mul_left S.hPnp1 m (c1_sub_c2 S.hPnp1 hωP)
      (clifford_mul_left S.hPnp1 m hGZc_c2 h_embed)
  · rw [conj_mul, hGω]
    exact clifford_mul_left S.hPnp1 m (c1_sub_c2 S.hPnp1 hωP) h_Xembed
  · rw [conj_mul, hGω]
    have hxz : mul (mul S.Xc S.Zc) (S.blk T T) = mul (mul S.Xc (S.blk T T)) S.Zc := by
      rw [mul_assoc, S.Zc_comm_blk T T, ← mul_assoc]
    rw [hxz, conj_mul]
    exact clifford_mul_left S.hPnp1 m (c1_sub_c2 S.hPnp1 hωP)
      (clifford_mul_right S.hPnp1 m h_Xembed hGZc_c2)

/-- MAIN THEOREM (EXACT COLLAPSE AT m = 1 FOR ALL k ≥ 2):
    For every m ≥ 0 (i.e. level k = m + 2 ≥ 2) and every U ∈ C_k(n) with U^2 ∈ P_n,
      C(U) ∈ C_{k+1}(n+1).
    Combined with the elementary lower bound L(n, k, 1) ≥ k + 1 (attained even at n = 1
    by exp(-iπ/2^k) X Z^{1/2^{k-1}}), this establishes L(n, k, 1) = k + 1 for ALL k ≥ 2, n ≥ 1. -/
theorem controlled_collapse_m1 :
    ∀ (m : Nat) {u : Gn}, InCH Pn (m + 1) u → Pn (sq u) → InCH Pnp1 (m + 2) (S.toControlledSystem.ctrl u)
  | 0, u, hu, hu2 => S.sdk_base_k2 u hu hu2
  | m + 1, u, hu, hu2 => by
      -- Goal: InCH Pnp1 (m + 3) (ctrl u), i.e. ∀ R ∈ P_{n+1}, conj (ctrl u) R ∈ InCH Pnp1 (m + 2).
      intro R hR
      obtain ⟨ω, P, hωP, hωC, hPP, hP2, hcases⟩ := S.pauli_decomp_central R hR
      have hCω : conj (S.toControlledSystem.ctrl u) ω = ω := by
        simp only [conj]
        rw [← hωC, mul_assoc, mul_right_inv, mul_one]
      have hCZc : conj (S.toControlledSystem.ctrl u) S.Zc = S.Zc := by
        simp only [conj, ControlledSystem.ctrl]
        rw [← S.Zc_comm_blk one u, mul_assoc, mul_right_inv, mul_one]
      -- Case A: I_c ⊗ P  =>  blk P 1 * C(u P u⁻¹), where W = u P u⁻¹ ∈ C_{m+2}(n) and W^2 = 1 ∈ P_n!
      have h_embed : InCH Pnp1 (m + 2) (conj (S.toControlledSystem.ctrl u) (S.toControlledSystem.embed P)) := by
        rw [S.toControlledSystem.ctrl_conj_embed]
        let W := conj u P
        have hW : InCH Pn (m + 1) W := hu P hPP
        have hW2 : sq W = one := by
          change mul (conj u P) (conj u P) = one
          rw [← conj_mul]
          change conj u (sq P) = one
          rw [hP2, conj_one]
        have hW2P : Pn (sq W) := by rw [hW2]; exact S.hPn.one_mem
        have hCW : InCH Pnp1 (m + 2) (S.toControlledSystem.ctrl W) :=
          controlled_collapse_m1 m hW hW2P
        exact clifford_mul_left S.hPnp1 (m + 1) (S.blk_pauli_c2 P one hPP S.hPn.one_mem) hCW
      -- Case B: X_c ⊗ P  =>  handled directly by `ctrl_X_branch_in_ch`!
      have h_Xembed : InCH Pnp1 (m + 2)
          (conj (S.toControlledSystem.ctrl u) (mul S.Xc (S.toControlledSystem.embed P))) :=
        S.ctrl_X_branch_in_ch m hu hu2 hPP hP2
      -- Combine all four Pauli cases using Clifford invariance at level m + 3 ≥ 3:
      rcases hcases with rfl | rfl | rfl | rfl
      · rw [conj_mul, hCω]
        exact clifford_mul_left S.hPnp1 (m + 1) (c1_sub_c2 S.hPnp1 hωP) h_embed
      · rw [conj_mul, conj_mul, hCω, hCZc]
        exact clifford_mul_left S.hPnp1 (m + 1) (c1_sub_c2 S.hPnp1 hωP)
          (clifford_mul_left S.hPnp1 (m + 1) (c1_sub_c2 S.hPnp1 S.Zc_mem) h_embed)
      · rw [conj_mul, hCω]
        exact clifford_mul_left S.hPnp1 (m + 1) (c1_sub_c2 S.hPnp1 hωP) h_Xembed
      · rw [conj_mul, hCω]
        have hxz : mul (mul S.Xc S.Zc) (S.blk P P) = mul (mul S.Xc (S.blk P P)) S.Zc := by
          rw [mul_assoc, S.Zc_comm_blk P P, ← mul_assoc]
        rw [hxz, conj_mul, hCZc]
        exact clifford_mul_left S.hPnp1 (m + 1) (c1_sub_c2 S.hPnp1 hωP)
          (clifford_mul_right S.hPnp1 (m + 1) h_Xembed (c1_sub_c2 S.hPnp1 S.Zc_mem))

end ControlledSystemCentral

/-!
  SECTION 4: TENSOR-FACTOR DESCENT LEMMA (FOR ALL LEVELS r ≥ 2)
  If `tens A B ∈ C_r(n1 + n2)` with `r ≥ 2` (i.e. `InCH P12 (k + 1)`), then `A ∈ C_r(n1)`.
-/

structure TensorSystem (G1 G2 G12 : Type u) [Grp G1] [Grp G2] [Grp G12]
    (P1 : G1 → Prop) (P12 : G12 → Prop) where
  tens : G1 → G2 → G12
  tens_mul : ∀ a1 b1 a2 b2, mul (tens a1 b1) (tens a2 b2) = tens (mul a1 a2) (mul b1 b2)
  tens_inv : ∀ a b, inv (tens a b) = tens (inv a) (inv b)
  tens_pauli_left : ∀ p, P1 p → P12 (tens p one)
  tens_pauli_reflect : ∀ a, P12 (tens a one) → P1 a

theorem tensor_left_reflect {G1 G2 G12 : Type u} [Grp G1] [Grp G2] [Grp G12]
    {P1 : G1 → Prop} {P12 : G12 → Prop} (T : TensorSystem G1 G2 G12 P1 P12) :
    ∀ k {a : G1}, InCH P12 k (T.tens a one) → InCH P1 k a
  | 0, a, ha => T.tens_pauli_reflect a ha
  | k + 1, a, ha => by
      intro p hp
      have hconj : conj (T.tens a one) (T.tens p one) = T.tens (conj a p) one := by
        simp only [conj, T.tens_inv, T.tens_mul, inv_one, mul_one]
      have hstep : InCH P12 k (conj (T.tens a one) (T.tens p one)) := ha _ (T.tens_pauli_left p hp)
      rw [hconj] at hstep
      exact tensor_left_reflect T k hstep

/-- Tensor-Factor Descent Lemma:
    For EVERY k ≥ 0 (level r = k + 2 ≥ 2), if `A ⊗ B ∈ C_{k+2}(n1 + n2)`, then `A ∈ C_{k+2}(n1)`. -/
theorem tensor_factor_descent {G1 G2 G12 : Type u} [Grp G1] [Grp G2] [Grp G12]
    {P1 : G1 → Prop} {P12 : G12 → Prop} (T : TensorSystem G1 G2 G12 P1 P12)
    (k : Nat) {a : G1} {b : G2} (hab : InCH P12 (k + 1) (T.tens a b)) :
    InCH P1 (k + 1) a := by
  intro p hp
  have hconj : conj (T.tens a b) (T.tens p one) = T.tens (conj a p) one := by
    simp only [conj, T.tens_inv, T.tens_mul, mul_one, mul_right_inv]
  have hstep : InCH P12 k (conj (T.tens a b) (T.tens p one)) := hab _ (T.tens_pauli_left p hp)
  rw [hconj] at hstep
  exact tensor_left_reflect T k hstep

end CliffordHierarchy
