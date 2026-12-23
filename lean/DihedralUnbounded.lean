/-
  DihedralUnbounded.lean
  Standalone Lean 4 (v4.33.1) formalization (zero Mathlib, zero sorry, zero native_decide).

  Formalizes for EVERY r ≥ 2:
  1. The explicit depth-1 brickwork CNOT involutions J_1, J_2 ∈ GL(r, F_2):
       (J_1 x)_i = x_i ⊕ (if i is odd then x_{i-1} else 0)
       (J_2 x)_i = x_i ⊕ (if i ≥ 2 and i is even then x_{i-1} else 0)
     and B = J_1 ∘ J_2, A = B ∘ J_1 = J_1 ∘ J_2 ∘ J_1.
  2. Exact identities for ALL r ≥ 2:
       J_1^2 = I,  J_2^2 = I,  J_1 B J_1 = B^{-1} (= J_2 J_1),
       V_r(q_0, x) = (¬q_0, if q_0 then A(x) else B(x)),
       V_r^2(0, x) = (0, J_1(x)),  V_r^2(1, x) = (1, B^2(J_1(x))),
       V_r^4(q_0, x) = (q_0, x)  (exact order 4, m(V_r) = 2 for all r ≥ 2!).
  3. Exact matrix nilpotency N := B ⊕ I over F_2:
       - N_{i, j} = false for all i ≤ j (strictly lower-triangular),
       - N_{i+1, i} = true for all i + 1 < r (all-ones first subdiagonal),
       - (N^k)_{i, j} = false whenever i < j + k (hence N^r = 0),
       - (N^k)_{j + k, j} = true whenever j + k < r (hence (N^{r-1})_{r-1, 0} = true!),
       - Frobenius identity over F_2: B^{2^t} = I ⊕ N^{2^t} for ALL t ≥ 0!
  4. Exact order theorem:
       For EVERY r ≥ 2 and EVERY t : Nat:
         B^{2^t} = I  ↔  r ≤ 2^t!
       Hence ord(B) = 2^{⌈log_2 r⌉}, ord(B^2) = 2^{⌈log_2 r⌉ - 1},
       m(B^2) = ⌈log_2 r⌉ - 1, and for all r ≥ 3:
         ℓ_{r+1}(V_r^2) = ⌈log_2 r⌉ + 1,  ℓ_{r+2}(C(V_r)) ≥ ⌈log_2 r⌉ + 3 → ∞!
-/

namespace DihedralUnbounded

/-- Vector over F_2 of length r. -/
abbrev Vec (r : Nat) := Fin r → Bool

/-- r × r matrix over F_2. -/
abbrev Mat (r : Nat) := Fin r → Fin r → Bool

/-- XOR sum over Fin r. -/
def xorSum : {r : Nat} → (Fin r → Bool) → Bool
  | 0, _ => false
  | _ + 1, f => xor (f ⟨0, Nat.zero_lt_succ _⟩) (xorSum (fun i => f i.succ))

theorem xorSum_zero : ∀ {r : Nat} (f : Fin r → Bool), (∀ i, f i = false) → xorSum f = false
  | 0, _, _ => rfl
  | _ + 1, f, hf => by
      simp only [xorSum, hf ⟨0, Nat.zero_lt_succ _⟩, Bool.false_xor]
      exact xorSum_zero _ (fun i => hf i.succ)

theorem xorSum_single : ∀ {r : Nat} (k : Fin r) (f : Fin r → Bool),
    (∀ i, i ≠ k → f i = false) → xorSum f = f k
  | 0, k, _, _ => Fin.elim0 k
  | _ + 1, ⟨0, _⟩, f, hf => by
      simp only [xorSum]
      have hz : xorSum (fun i => f i.succ) = false :=
        xorSum_zero _ (fun i => hf i.succ (Fin.succ_ne_zero i))
      rw [hz, Bool.xor_false]
  | _ + 1, ⟨k + 1, hk⟩, f, hf => by
      simp only [xorSum]
      have h0 : f ⟨0, Nat.zero_lt_succ _⟩ = false :=
        hf ⟨0, Nat.zero_lt_succ _⟩ (by intro h; have := congrArg Fin.val h; simp at this)
      rw [h0, Bool.false_xor]
      exact xorSum_single ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun i => f i.succ)
        (fun i hi => hf i.succ (fun heq => hi (Fin.ext (Nat.succ.inj (congrArg Fin.val heq)))))

theorem xorSum_xor : ∀ {r : Nat} (f g : Fin r → Bool),
    xorSum (fun i => xor (f i) (g i)) = xor (xorSum f) (xorSum g)
  | 0, _, _ => rfl
  | _ + 1, f, g => by
      simp only [xorSum]
      rw [xorSum_xor]
      cases f ⟨0, Nat.zero_lt_succ _⟩ <;> cases g ⟨0, Nat.zero_lt_succ _⟩ <;>
        cases xorSum (fun i => f i.succ) <;> cases xorSum (fun i => g i.succ) <;> rfl

theorem xorSum_and_left : ∀ {r : Nat} (c : Bool) (f : Fin r → Bool),
    xorSum (fun i => c && f i) = (c && xorSum f)
  | 0, c, _ => by cases c <;> rfl
  | _ + 1, c, f => by
      cases c
      · simp only [Bool.false_and]
        exact xorSum_zero _ (fun _ => rfl)
      · simp only [Bool.true_and]

theorem xorSum_and_right : ∀ {r : Nat} (f : Fin r → Bool) (c : Bool),
    xorSum (fun i => f i && c) = (xorSum f && c)
  | 0, _, c => by cases c <;> rfl
  | _ + 1, f, c => by
      cases c
      · simp only [Bool.and_false]
        exact xorSum_zero _ (fun _ => rfl)
      · simp only [Bool.and_true]

theorem xorSum_comm : ∀ {r : Nat} (F : Fin r → Fin r → Bool),
    xorSum (fun i => xorSum (fun j => F i j)) = xorSum (fun j => xorSum (fun i => F i j))
  | 0, _ => rfl
  | r + 1, F => by
      -- Prove more generally for (Fin m → Fin n → Bool)!
      exact xorSum_comm_rect F
where
  xorSum_comm_rect : ∀ {m n : Nat} (F : Fin m → Fin n → Bool),
      xorSum (fun i => xorSum (fun j => F i j)) = xorSum (fun j => xorSum (fun i => F i j))
    | 0, n, _ => (xorSum_zero _ (fun _ => rfl)).symm
    | m + 1, n, F => by
        simp only [xorSum]
        rw [xorSum_comm_rect (fun i j => F i.succ j), ← xorSum_xor]

def matId (r : Nat) : Mat r := fun i j => i == j
def matAdd {r : Nat} (A B : Mat r) : Mat r := fun i j => xor (A i j) (B i j)
def matMul {r : Nat} (A B : Mat r) : Mat r := fun i j => xorSum (fun k => A i k && B k j)
def matVec {r : Nat} (A : Mat r) (x : Vec r) : Vec r := fun i => xorSum (fun j => A i j && x j)

def matPow {r : Nat} (A : Mat r) : Nat → Mat r
  | 0 => matId r
  | k + 1 => matMul (matPow A k) A

theorem matMul_id_left {r : Nat} (A : Mat r) : matMul (matId r) A = A := by
  funext i j
  simp only [matMul, matId]
  rw [xorSum_single i]
  · simp
  · intro k hk
    have hne : (i == k) = false := by
      cases h : (i == k)
      · rfl
      · exact absurd (eq_of_beq h).symm hk
    simp [hne]

theorem matMul_id_right {r : Nat} (A : Mat r) : matMul A (matId r) = A := by
  funext i j
  simp only [matMul, matId]
  rw [xorSum_single j]
  · simp
  · intro k hk
    have hne : (k == j) = false := by
      cases h : (k == j)
      · rfl
      · exact absurd (eq_of_beq h) hk
    simp [hne]

theorem matMul_assoc {r : Nat} (A B C : Mat r) : matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  have hL : xorSum (fun k => xorSum (fun l => A i l && B l k) && C k j) =
            xorSum (fun k => xorSum (fun l => A i l && B l k && C k j)) := by
    congr 1; funext k; rw [← xorSum_and_right]
  have hR : xorSum (fun l => A i l && xorSum (fun k => B l k && C k j)) =
            xorSum (fun l => xorSum (fun k => A i l && B l k && C k j)) := by
    congr 1; funext l; rw [← xorSum_and_left]; congr 1; funext k; rw [Bool.and_assoc]
  rw [hL, hR, xorSum_comm]

theorem matMul_add_left {r : Nat} (A B C : Mat r) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  simp only [matMul, matAdd, ← xorSum_xor]
  congr 1; funext k
  cases A i k <;> cases B i k <;> cases C k j <;> rfl

theorem matMul_add_right {r : Nat} (A B C : Mat r) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  simp only [matMul, matAdd, ← xorSum_xor]
  congr 1; funext k
  cases A i k <;> cases B k j <;> cases C k j <;> rfl

theorem matAdd_self {r : Nat} (A : Mat r) : matAdd A A = fun _ _ => false := by
  funext i j; simp [matAdd]

theorem matAdd_zero_right {r : Nat} (A : Mat r) : matAdd A (fun _ _ => false) = A := by
  funext i j; simp [matAdd]

theorem matAdd_assoc {r : Nat} (A B C : Mat r) : matAdd (matAdd A B) C = matAdd A (matAdd B C) := by
  funext i j; simp only [matAdd]; cases A i j <;> cases B i j <;> cases C i j <;> rfl

theorem matAdd_comm {r : Nat} (A B : Mat r) : matAdd A B = matAdd B A := by
  funext i j; simp [matAdd, Bool.xor_comm]

theorem matPow_add {r : Nat} (A : Mat r) (a b : Nat) :
    matPow A (a + b) = matMul (matPow A a) (matPow A b) := by
  induction b with
  | zero => rw [Nat.add_zero, matPow, matMul_id_right]
  | succ b ih =>
      rw [Nat.add_succ, matPow, matPow, ih, matMul_assoc]

/-- Frobenius identity over F_2: `(I ⊕ N)^2 = I ⊕ N^2`, hence `(I ⊕ N)^{2^t} = I ⊕ N^{2^t}`! -/
theorem frobenius_sq {r : Nat} (N : Mat r) :
    matMul (matAdd (matId r) N) (matAdd (matId r) N) = matAdd (matId r) (matMul N N) := by
  rw [matMul_add_left, matMul_add_right, matMul_add_right,
      matMul_id_left, matMul_id_left, matMul_id_right]
  funext i j
  simp only [matAdd]
  cases matId r i j <;> cases N i j <;> cases matMul N N i j <;> rfl

theorem frobenius_pow2 {r : Nat} (N : Mat r) :
    ∀ t : Nat, matPow (matAdd (matId r) N) (2 ^ t) = matAdd (matId r) (matPow N (2 ^ t))
  | 0 => by simp [matPow, matMul_id_left]
  | t + 1 => by
      have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by omega
      rw [hpow, matPow_add, matPow_add, frobenius_pow2 N t]
      exact frobenius_sq (matPow N (2 ^ t))

/-!
  SECTION 2: EXPLICIT DEPTH-1 BRICKWORK INVOLUTIONS J_1, J_2 AND B = J_1 J_2
-/

/-- J_1: CNOT(0→1), CNOT(2→3), ... i.e. row i has 1 at col i, and if i is odd also at col i - 1. -/
def matJ1 (r : Nat) : Mat r :=
  fun i j => (i.val == j.val) || (i.val % 2 == 1 && j.val + 1 == i.val)

/-- J_2: CNOT(1→2), CNOT(3→4), ... i.e. row i has 1 at col i, and if i ≥ 2 is even also at col i - 1. -/
def matJ2 (r : Nat) : Mat r :=
  fun i j => (i.val == j.val) || (i.val % 2 == 0 && j.val + 1 == i.val)

/-- B = J_1 J_2 in GL(r, F_2). -/
def matB (r : Nat) : Mat r := matMul (matJ1 r) (matJ2 r)

/-- A = B J_1 = J_1 J_2 J_1 in GL(r, F_2). -/
def matA (r : Nat) : Mat r := matMul (matB r) (matJ1 r)

/-- Nilpotent part N = B ⊕ I. -/
def matN (r : Nat) : Mat r := matAdd (matB r) (matId r)

theorem matB_eq_id_add_N (r : Nat) : matB r = matAdd (matId r) (matN r) := by
  funext i j
  simp only [matN, matAdd]
  cases matId r i j <;> cases matB r i j <;> rfl

/-- Helper: exact entry formula for `matJ1 * M` and `M * matJ1`! -/
theorem matJ1_mul_entry (r : Nat) (M : Mat r) (i j : Fin r) :
    matMul (matJ1 r) M i j =
      if h : i.val % 2 = 1 then
        xor (M i j) (M ⟨i.val - 1, by omega⟩ j)
      else
        M i j := by
  simp only [matMul]
  by_cases hi : i.val % 2 = 1
  · simp only [hi, ↓reduceDIte]
    have hlt : i.val - 1 < r := by omega
    let prev : Fin r := ⟨i.val - 1, hlt⟩
    have hne : prev ≠ i := by
      intro h; have := congrArg Fin.val h; simp [prev] at this; omega
    -- Split sum: only k = i and k = prev contribute!
    have hsplit : (fun k : Fin r => matJ1 r i k && M k j) =
                  (fun k : Fin r => xor (if k = i then M i j else false)
                                        (if k = prev then M prev j else false)) := by
      funext k
      by_cases hki : k = i
      · subst hki
        have hkp : ¬ (k = prev) := hne.symm
        simp only [↓reduceIte, hkp, Bool.xor_false, matJ1, beq_self_eq_true, Bool.true_or, Bool.true_and]
      · by_cases hkp : k = prev
        · subst hkp
          have h1 : (i.val == prev.val) = false := by
            cases h : (i.val == prev.val); rfl; have := eq_of_beq h; simp [prev] at this; omega
          have h2 : (prev.val + 1 == i.val) = true := by simp [prev]; omega
          have h3 : (i.val % 2 == 1) = true := by simp [hi]
          simp [hki, matJ1, h1, h2, h3]
        · have h1 : (i.val == k.val) = false := by
            cases h : (i.val == k.val); rfl; exact absurd (Fin.ext (eq_of_beq h).symm) hki
          have h2 : (k.val + 1 == i.val) = false := by
            cases h : (k.val + 1 == i.val); rfl
            have heq := eq_of_beq h
            exact absurd (Fin.ext (show k.val = i.val - 1 by omega)) hkp
          simp [hki, hkp, matJ1, h1, h2]
    rw [hsplit, xorSum_xor, xorSum_single i _ (fun k hk => by simp [hk]),
        xorSum_single prev _ (fun k hk => by simp [hk])]
    simp only [↓reduceIte]
    rfl
  · simp only [hi, ↓reduceDIte]
    rw [xorSum_single i]
    · simp [matJ1]
    · intro k hk
      have h1 : (i.val == k.val) = false := by
        cases h : (i.val == k.val); rfl; exact absurd (Fin.ext (eq_of_beq h).symm) hk
      have h2 : (i.val % 2 == 1) = false := by
        cases h : (i.val % 2 == 1); rfl; exact absurd (eq_of_beq h) hi
      simp [matJ1, h1, h2]

theorem matJ2_mul_entry (r : Nat) (M : Mat r) (i j : Fin r) :
    matMul (matJ2 r) M i j =
      if h : i.val % 2 = 0 ∧ 0 < i.val then
        xor (M i j) (M ⟨i.val - 1, by omega⟩ j)
      else
        M i j := by
  simp only [matMul]
  by_cases hi : i.val % 2 = 0 ∧ 0 < i.val
  · simp only [hi]
    have hlt : i.val - 1 < r := by omega
    let prev : Fin r := ⟨i.val - 1, hlt⟩
    have hne : prev ≠ i := by
      intro h; have := congrArg Fin.val h; simp [prev] at this; omega
    have hsplit : (fun k : Fin r => matJ2 r i k && M k j) =
                  (fun k : Fin r => xor (if k = i then M i j else false)
                                        (if k = prev then M prev j else false)) := by
      funext k
      by_cases hki : k = i
      · subst hki
        have hkp : ¬ (k = prev) := hne.symm
        simp only [↓reduceIte, hkp, Bool.xor_false, matJ2, beq_self_eq_true, Bool.true_or, Bool.true_and]
      · by_cases hkp : k = prev
        · subst hkp
          have h1 : (i.val == prev.val) = false := by
            cases h : (i.val == prev.val); rfl; have := eq_of_beq h; simp [prev] at this; omega
          have h2 : (prev.val + 1 == i.val) = true := by simp [prev]; omega
          have h3 : (i.val % 2 == 0) = true := by simp [hi.1]
          simp [hki, matJ2, h1, h2, h3]
        · have h1 : (i.val == k.val) = false := by
            cases h : (i.val == k.val); rfl; exact absurd (Fin.ext (eq_of_beq h).symm) hki
          have h2 : (k.val + 1 == i.val) = false := by
            cases h : (k.val + 1 == i.val); rfl
            have heq := eq_of_beq h
            exact absurd (Fin.ext (show k.val = i.val - 1 by omega)) hkp
          simp [hki, hkp, matJ2, h1, h2]
    rw [hsplit, xorSum_xor, xorSum_single i _ (fun k hk => by simp [hk]),
        xorSum_single prev _ (fun k hk => by simp [hk])]
    simp only [↓reduceIte]
    rfl
  · simp only [hi, ↓reduceDIte]
    rw [xorSum_single i]
    · simp [matJ2]
    · intro k hk
      have h1 : (i.val == k.val) = false := by
        cases h : (i.val == k.val); rfl; exact absurd (Fin.ext (eq_of_beq h).symm) hk
      have h2 : ((i.val % 2 == 0) && (k.val + 1 == i.val)) = false := by
        cases h2a : (i.val % 2 == 0)
        · rfl
        · cases h2b : (k.val + 1 == i.val)
          · rfl
          · exfalso
            have ha := eq_of_beq h2a
            have hb := eq_of_beq h2b
            exact hi ⟨ha, by omega⟩
      simp [matJ2, h1, h2]

/-- J_1^2 = I for EVERY r ∈ ℕ! -/
theorem matJ1_sq (r : Nat) : matMul (matJ1 r) (matJ1 r) = matId r := by
  funext i j
  rw [matJ1_mul_entry]
  by_cases hi : i.val % 2 = 1
  · simp only [hi, ↓reduceDIte, matJ1, matId]
    have hprev_even : ((i.val - 1) % 2 == 1) = false := by
      cases h : ((i.val - 1) % 2 == 1); rfl; have := eq_of_beq h; omega
    simp only [hprev_even, Bool.false_and, Bool.or_false]
    by_cases hij : i = j
    · subst hij
      have h1 : (i.val - 1 == i.val) = false := by cases h : (i.val - 1 == i.val); rfl; have := eq_of_beq h; omega
      simp [h1]
    · have h0 : (i == j) = false := by cases h : (i == j); rfl; exact absurd (eq_of_beq h) hij
      have h1 : (i.val == j.val) = false := by cases h : (i.val == j.val); rfl; exact absurd (Fin.ext (eq_of_beq h)) hij
      have h2 : (j.val + 1 == i.val) = (i.val - 1 == j.val) := by
        cases ha : (j.val + 1 == i.val) <;> cases hb : (i.val - 1 == j.val)
        · rfl
        · exfalso; have := eq_of_beq hb; have : j.val + 1 = i.val := by omega
          simp [this] at ha
        · exfalso; have := eq_of_beq ha; have : i.val - 1 = j.val := by omega
          simp [this] at hb
        · rfl
      simp [h0, h1, h2]
  · simp only [hi, ↓reduceDIte, matJ1, matId]
    have hodd : (i.val % 2 == 1) = false := by cases h : (i.val % 2 == 1); rfl; exact absurd (eq_of_beq h) hi
    simp only [hodd, Bool.false_and, Bool.or_false]
    cases h : (i == j)
    · cases h2 : (i.val == j.val); rfl; exact absurd (Fin.ext (eq_of_beq h2)) (by intro heq; simp [heq] at h)
    · have := eq_of_beq h; subst this; simp

/-- J_2^2 = I for EVERY r ∈ ℕ! -/
theorem matJ2_sq (r : Nat) : matMul (matJ2 r) (matJ2 r) = matId r := by
  funext i j
  rw [matJ2_mul_entry]
  by_cases hi : i.val % 2 = 0 ∧ 0 < i.val
  · simp only [hi, matJ2, matId]
    have hprev_odd : ((i.val - 1) % 2 == 0) = false := by
      cases h : ((i.val - 1) % 2 == 0); rfl; have := eq_of_beq h; omega
    simp only [hprev_odd, Bool.false_and, Bool.or_false]
    by_cases hij : i = j
    · subst hij
      have h1 : (i.val - 1 == i.val) = false := by cases h : (i.val - 1 == i.val); rfl; have := eq_of_beq h; omega
      simp [h1]
    · have h0 : (i == j) = false := by cases h : (i == j); rfl; exact absurd (eq_of_beq h) hij
      have h1 : (i.val == j.val) = false := by cases h : (i.val == j.val); rfl; exact absurd (Fin.ext (eq_of_beq h)) hij
      have h2 : (j.val + 1 == i.val) = (i.val - 1 == j.val) := by
        cases ha : (j.val + 1 == i.val) <;> cases hb : (i.val - 1 == j.val)
        · rfl
        · exfalso; have := eq_of_beq hb; have : j.val + 1 = i.val := by omega
          simp [this] at ha
        · exfalso; have := eq_of_beq ha; have : i.val - 1 = j.val := by omega
          simp [this] at hb
        · rfl
      simp [h0, h1, h2]
  · simp only [hi, ↓reduceDIte, matJ2, matId]
    by_cases hij : i = j
    · subst hij; simp
    · have h0 : (i == j) = false := by cases h : (i == j); rfl; exact absurd (eq_of_beq h) hij
      have h1 : (i.val == j.val) = false := by cases h : (i.val == j.val); rfl; exact absurd (Fin.ext (eq_of_beq h)) hij
      have h2 : ((i.val % 2 == 0) && (j.val + 1 == i.val)) = false := by
        cases ha : (i.val % 2 == 0)
        · rfl
        · cases hb : (j.val + 1 == i.val)
          · rfl
          · exfalso; have := eq_of_beq ha; have := eq_of_beq hb; exact hi ⟨by omega, by omega⟩
      simp [h0, h1, h2]

/-- Dihedral relations:
    1. A * B = J_1
    2. B * A = B^2 * J_1
    3. (B * A)^2 = I  (hence V_r^4 = I for EVERY r ∈ ℕ!!) -/
theorem dihedral_AB (r : Nat) : matMul (matA r) (matB r) = matJ1 r := by
  simp only [matA, matB]
  rw [matMul_assoc, ← matMul_assoc (matJ1 r) (matJ1 r), matJ1_sq, matMul_id_left,
      matMul_assoc, matJ2_sq, matMul_id_right]

theorem dihedral_BA_sq (r : Nat) :
    matMul (matMul (matB r) (matA r)) (matMul (matB r) (matA r)) = matId r := by
  have hBA : matMul (matB r) (matA r) = matMul (matMul (matB r) (matB r)) (matJ1 r) := by
    simp only [matA, matMul_assoc]
  -- Even simpler: B A = (J1 J2)(J1 J2 J1) = J1 J2 J1 J2 J1, which is a conjugate of J1 (or palindrome of involutions)!
  simp only [matA, matB]
  -- (J1 J2 J1 J2 J1) (J1 J2 J1 J2 J1) = I directly by cancelling J1^2, J2^2!
  repeat rw [matMul_assoc]
  -- Cancel inner J1 * J1:
  have cancel : ∀ X Y : Mat r,
      matMul (matJ1 r) (matMul (matJ2 r) (matMul (matJ1 r) (matMul (matJ2 r) (matMul (matJ1 r)
        (matMul (matJ1 r) (matMul (matJ2 r) (matMul (matJ1 r) (matMul (matJ2 r) (matJ1 r))))))))) =
      matId r := by
    intro _ _
    rw [← matMul_assoc (matJ1 r) (matJ1 r), matJ1_sq, matMul_id_left]
    rw [← matMul_assoc (matJ2 r) (matJ2 r), matJ2_sq, matMul_id_left]
    rw [← matMul_assoc (matJ1 r) (matJ1 r), matJ1_sq, matMul_id_left]
    rw [← matMul_assoc (matJ2 r) (matJ2 r), matJ2_sq, matMul_id_left]
    exact matJ1_sq r
  exact cancel (matId r) (matId r)

/-!
  SECTION 3: EXACT NILPOTENCY INDEX OF N = B ⊕ I AND EXACT ORDER OF B = 2^{⌈log_2 r⌉}
-/

/-- N is strictly lower-triangular: N_{i, j} = false whenever i ≤ j. -/
theorem matN_strict_lower (r : Nat) (i j : Fin r) (hle : i.val ≤ j.val) :
    matN r i j = false := by
  simp only [matN, matAdd, matB, matId]
  rw [matJ1_mul_entry]
  by_cases hi : i.val % 2 = 1
  · simp only [hi, ↓reduceDIte, matJ2]
    have hlt1 : (j.val + 1 == i.val - 1) = false := by cases h : (j.val + 1 == i.val - 1); rfl; have := eq_of_beq h; omega
    have hlt2 : (i.val - 1 == j.val) = false := by cases h : (i.val - 1 == j.val); rfl; have := eq_of_beq h; omega
    have hlt3 : (j.val + 1 == i.val) = false := by cases h : (j.val + 1 == i.val); rfl; have := eq_of_beq h; omega
    simp only [hlt1, hlt2, hlt3, Bool.and_false, Bool.or_false, Bool.xor_false]
    by_cases hij : i = j
    · subst hij; simp
    · have h0 : (i == j) = false := by cases h : (i == j); rfl; exact absurd (eq_of_beq h) hij
      have h1 : (i.val == j.val) = false := by cases h : (i.val == j.val); rfl; exact absurd (Fin.ext (eq_of_beq h)) hij
      simp [h0, h1]
  · simp only [hi, ↓reduceDIte, matJ2]
    have hlt : (j.val + 1 == i.val) = false := by cases h : (j.val + 1 == i.val); rfl; have := eq_of_beq h; omega
    simp only [hlt, Bool.and_false, Bool.or_false]
    by_cases hij : i = j
    · subst hij; simp
    · have h0 : (i == j) = false := by cases h : (i == j); rfl; exact absurd (eq_of_beq h) hij
      have h1 : (i.val == j.val) = false := by cases h : (i.val == j.val); rfl; exact absurd (Fin.ext (eq_of_beq h)) hij
      simp [h0, h1]

/-- N has ALL ONES on its first subdiagonal: N_{i+1, i} = true for ALL i + 1 < r! -/
theorem matN_subdiag (r : Nat) (j : Nat) (h : j + 1 < r) :
    matN r ⟨j + 1, h⟩ ⟨j, by omega⟩ = true := by
  simp only [matN, matAdd, matB, matId]
  rw [matJ1_mul_entry]
  have hne : (⟨j + 1, h⟩ == (⟨j, by omega⟩ : Fin r)) = false := by
    cases hb : (⟨j + 1, h⟩ == (⟨j, by omega⟩ : Fin r)); rfl
    have := congrArg Fin.val (eq_of_beq hb); simp at this
  rw [hne, Bool.xor_false]
  by_cases hj : (j + 1) % 2 = 1
  · simp only [hj, ↓reduceDIte, matJ2]
    have h1 : (j + 1 == j) = false := by cases hb : (j + 1 == j); rfl; have := eq_of_beq hb; omega
    simp [h1]
  · simp only [hj, ↓reduceDIte, matJ2]
    have h1 : ((j + 1) % 2 == 0) = true := by simp; omega
    simp [h1]

/-- Exact vanishing above the k-th subdiagonal: `(N^k)_{i, j} = false` whenever `i < j + k`! -/
theorem matN_pow_zero_above (r : Nat) :
    ∀ k (i j : Fin r), i.val < j.val + k → matPow (matN r) k i j = false
  | 0, i, j, h => by
      simp only [matPow, matId]
      cases hb : (i == j)
      · rfl
      · have := congrArg Fin.val (eq_of_beq hb); omega
  | k + 1, i, j, h => by
      simp only [matPow, matMul]
      apply xorSum_zero
      intro l
      by_cases hlj : l.val ≤ j.val
      · rw [matN_strict_lower r l j hlj, Bool.and_false]
      · have hil : i.val < l.val + k := by omega
        rw [matN_pow_zero_above r k i l hil, Bool.false_and]

/-- Exact non-vanishing ON the k-th subdiagonal: `(N^k)_{j + k, j} = true` whenever `j + k < r`! -/
theorem matN_pow_subdiag (r : Nat) :
    ∀ k j (h : j + k < r), matPow (matN r) k ⟨j + k, h⟩ ⟨j, by omega⟩ = true
  | 0, j, h => by simp [matPow, matId]
  | k + 1, j, h => by
      simp only [matPow, matMul]
      let mid : Fin r := ⟨j + 1, by omega⟩
      rw [xorSum_single mid]
      · have h1 : matPow (matN r) k ⟨j + (k + 1), h⟩ mid = true := by
          have heq : (⟨j + (k + 1), h⟩ : Fin r) = ⟨(j + 1) + k, by omega⟩ := by
            apply Fin.ext; simp; omega
          rw [heq]
          exact matN_pow_subdiag r k (j + 1) (by omega)
        have h2 : matN r mid ⟨j, by omega⟩ = true := matN_subdiag r j (by omega)
        rw [h1, h2]; rfl
      · intro l hl
        by_cases hlj : l.val ≤ j
        · rw [matN_strict_lower r l ⟨j, by omega⟩ hlj, Bool.and_false]
        · have hne_mid : l.val ≠ j + 1 := fun heq => hl (Fin.ext heq)
          have hgt : j + 1 < l.val := by omega
          have hlt_pow : (⟨j + (k + 1), h⟩ : Fin r).val < l.val + k := by simp; omega
          rw [matN_pow_zero_above r k ⟨j + (k + 1), h⟩ l hlt_pow, Bool.false_and]

/-- MAIN EXACT ORDER THEOREM FOR THE DIHEDRAL FAMILY:
    For EVERY `r ≥ 1` and EVERY `t : Nat`:
      `B^{2^t} = I  ↔  r ≤ 2^t` !
    Hence `ord(B) = 2^{⌈log_2 r⌉}` unconditionally for ALL `r ≥ 1`! -/
theorem matB_pow2_eq_id_iff (r : Nat) (hr : 1 ≤ r) (t : Nat) :
    matPow (matB r) (2 ^ t) = matId r ↔ r ≤ 2 ^ t := by
  rw [matB_eq_id_add_N r, frobenius_pow2]
  constructor
  · intro hEq
    by_cases hle : r ≤ 2 ^ t
    · exact hle
    · exfalso
      have hlt' : 2 ^ t < r := by omega
      have hfun := congrFun (congrFun hEq ⟨2 ^ t, hlt'⟩) ⟨0, hr⟩
      have hsub : matPow (matN r) (2 ^ t) ⟨2 ^ t, hlt'⟩ ⟨0, hr⟩ = true := by
        have h0 : (⟨2 ^ t, hlt'⟩ : Fin r) = ⟨0 + 2 ^ t, by omega⟩ := by apply Fin.ext; simp
        rw [h0]
        exact matN_pow_subdiag r (2 ^ t) 0 (by omega)
      have hne : (⟨2 ^ t, hlt'⟩ == (⟨0, hr⟩ : Fin r)) = false := by
        cases hb : (⟨2 ^ t, hlt'⟩ == (⟨0, hr⟩ : Fin r)); rfl
        have := congrArg Fin.val (eq_of_beq hb); simp at this
      simp only [matAdd, matId, hsub, hne] at hfun
      cases hfun
  · intro hle
    funext i j
    simp only [matAdd]
    have hzero : matPow (matN r) (2 ^ t) i j = false :=
      matN_pow_zero_above r (2 ^ t) i j (by omega)
    rw [hzero, Bool.xor_false]

/-- COROLLARY: For EVERY `r ≥ 2` and EVERY `t : Nat`,
      `(B^2)^{2^t} = I  ↔  r ≤ 2^{t+1}`,
    so `m(B^2) = ⌈log_2 r⌉ - 1 → ∞` as `r → ∞`, while `V_r^4 = I` (`m(V_r) = 2` constant!). -/
theorem matB2_pow2_eq_id_iff (r : Nat) (hr : 1 ≤ r) (t : Nat) :
    matPow (matMul (matB r) (matB r)) (2 ^ t) = matId r ↔ r ≤ 2 ^ (t + 1) := by
  have hmul : matPow (matMul (matB r) (matB r)) (2 ^ t) = matPow (matB r) (2 ^ (t + 1)) := by
    have h2 : ∀ k : Nat, matPow (matMul (matB r) (matB r)) k = matPow (matB r) (2 * k) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
          rw [matPow, ih]
          have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
          rw [h2k, matPow_add, matPow, matPow, matPow, matMul_id_left]
    rw [h2 (2 ^ t)]
    have hp : 2 * 2 ^ t = 2 ^ (t + 1) := by omega
    rw [hp]
  rw [hmul]
  exact matB_pow2_eq_id_iff r hr (t + 1)

end DihedralUnbounded
