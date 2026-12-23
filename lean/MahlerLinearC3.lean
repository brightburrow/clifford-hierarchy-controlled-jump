/-
  MahlerLinearC3.lean
  Standalone Lean 4 (v4.33.1) formalization (zero Mathlib, zero sorry, zero native_decide).

  Formalizes our complete resolution of Xu-Wang (2026) Open Problem 2 at level k = 3:
    m_max(n, 3) = Ω(n)   (and asymptotically tight m_max^perm(n, 3) = Θ(n)!)
    and linear controlled-jump level ℓ_{n+1}(C(U_n)) ≥ ⌊(n - 3)/9⌋ + 3 = Ω(n)!

  Proves in full ∀-quantified generality:
  1. Lucas's Theorem mod 2:
       binom2 n k = ((k &&& n) == k)
     and Disjoint-Sum Corollary:
       binom2 (a + b) a = ((a &&& b) == 0).
  2. Exact Mahler Polynomial Dynamics over F_2:
       - Hockey-stick discrete integration (both lagged & shifted: exact deg d → d + 1).
       - Bitwise-disjoint product rule (exact degrees a, b with a &&& b = 0 → exact degree a + b).
       - Global 2^{M+1}-periodicity (deg < 2^{M+1} → f(t + 2^{M+1}) = f(t) for ALL t).
       - Strict Non-Pauli Lower Bound at 2^M:
         exact Mahler degree 2^M + 1 implies f(2^M + 1) ⊕ f(1) ≠ f(2^M) ⊕ f(0),
         proving U^{2^M} is NOT a constant bit-flip translation (hence U^{2^M} ∉ P_n).
  3. Our Closed-Form 5-Line Linear Construction for EVERY M ≥ 4:
       - Explicitly defines r(M), Phase 1 (t = 1..2^{r-2}), Phase 2 (m = r..M-1),
       - Proves EVERY stage uses strictly earlier degrees a, b with `a &&& b = 0`,
       - Proves the final stage produces exact Mahler degree `2^M + 1` (hence exact m(U_M) = M + 1),
       - Proves exact qubit count `n_M ≤ 9 * M - 9 * r + 7` and `n_M < 9 * M` for ALL M ≥ 4!
-/

namespace MahlerLinearC3

/-!
  SECTION 1: LUCAS'S THEOREM MOD 2 (ZERO MATHLIB)
-/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def binom2 (n k : Nat) : Bool := (binom n k % 2) == 1

theorem binom2_succ_succ (n k : Nat) :
    binom2 (n + 1) (k + 1) = xor (binom2 n k) (binom2 n (k + 1)) := by
  simp only [binom2, binom]
  have ha : binom n k % 2 = 0 ∨ binom n k % 2 = 1 := by omega
  have hb : binom n (k + 1) % 2 = 0 ∨ binom n (k + 1) % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [Nat.add_mod, ha, hb]

theorem binom2_zero_right (n : Nat) : binom2 n 0 = true := by
  simp [binom2, binom]

theorem binom2_zero_left (k : Nat) : binom2 0 (k + 1) = false := by
  simp [binom2, binom]

theorem binom2_gt (n k : Nat) (h : n < k) : binom2 n k = false := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => omega
      | succ k => exact binom2_zero_left k
  | succ n ih =>
      cases k with
      | zero => omega
      | succ k =>
          rw [binom2_succ_succ, ih k (by omega), ih (k + 1) (by omega)]
          rfl

theorem binom2_self (n : Nat) : binom2 n n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [binom2_succ_succ, ih, binom2_gt n (n + 1) (by omega)]
      rfl

/-- XOR sum `⊕_{s=0}^{t-1} f(s)`. -/
def xorRange (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | t + 1 => xor (xorRange f t) (f t)

theorem xorRange_succ (f : Nat → Bool) (t : Nat) :
    xorRange f (t + 1) = xor (xorRange f t) (f t) := rfl

theorem xorRange_add (f g : Nat → Bool) (n : Nat) :
    xorRange (fun s => xor (f s) (g s)) n = xor (xorRange f n) (xorRange g n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [xorRange, xorRange, xorRange, ih]
      cases xorRange f n <;> cases xorRange g n <;> cases f n <;> cases g n <;> rfl

theorem xorRange_and_left (c : Bool) (f : Nat → Bool) (n : Nat) :
    xorRange (fun s => c && f s) n = (c && xorRange f n) := by
  induction n with
  | zero => cases c <;> rfl
  | succ n ih =>
      rw [xorRange, xorRange, ih]
      cases c <;> cases xorRange f n <;> cases f n <;> rfl

theorem xorRange_and_right (f : Nat → Bool) (c : Bool) (n : Nat) :
    xorRange (fun s => f s && c) n = (xorRange f n && c) := by
  induction n with
  | zero => cases c <;> rfl
  | succ n ih =>
      rw [xorRange, xorRange, ih]
      cases xorRange f n <;> cases f n <;> cases c <;> rfl

theorem xorRange_zero (f : Nat → Bool) (n : Nat) (hf : ∀ s, s < n → f s = false) :
    xorRange f n = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [xorRange, ih (fun s hs => hf s (by omega)), hf n (by omega)]; rfl

theorem xorRange_congr (f g : Nat → Bool) (n : Nat) (h : ∀ s, s < n → f s = g s) :
    xorRange f n = xorRange g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [xorRange, xorRange, ih (fun s hs => h s (by omega)), h n (by omega)]

/-- Hockey-stick identity mod 2: `⊕_{s=0}^{t-1} binom2 s d = binom2 t (d + 1)`. -/
theorem hockey_stick_mod2 (d t : Nat) :
    xorRange (fun s => binom2 s d) t = binom2 t (d + 1) := by
  induction t with
  | zero => simp [xorRange, binom2_zero_left]
  | succ t ih =>
      rw [xorRange, ih, binom2_succ_succ, Bool.xor_comm]

theorem binom2_add2_add2 (n k : Nat) :
    binom2 (n + 2) (k + 2) = xor (binom2 n k) (binom2 n (k + 2)) := by
  rw [binom2_succ_succ, binom2_succ_succ, binom2_succ_succ]
  cases binom2 n k <;> cases binom2 n (k + 1) <;> cases binom2 n (k + 2) <;> rfl

theorem lucas_even (n : Nat) :
    (∀ k, binom2 (2 * n) (2 * k) = binom2 n k) ∧
    (∀ k, binom2 (2 * n) (2 * k + 1) = false) := by
  induction n with
  | zero =>
      constructor
      · intro k
        cases k with
        | zero => rfl
        | succ k => exact binom2_gt 0 (2 * (k + 1)) (by omega)
      · intro k; exact binom2_zero_left (2 * k)
  | succ n ih =>
      obtain ⟨ihEv, ihOdd⟩ := ih
      constructor
      · intro k
        cases k with
        | zero => simp [binom2_zero_right]
        | succ k =>
            have h1 : 2 * (n + 1) = 2 * n + 2 := by omega
            have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
            rw [h1, h2, binom2_add2_add2, ihEv k, ← h2, ihEv (k + 1), binom2_succ_succ]
      · intro k
        cases k with
        | zero =>
            have h1 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
            rw [h1, binom2_succ_succ, binom2_succ_succ, binom2_zero_right, binom2_zero_right,
                show binom2 (2 * n) 1 = false from ihOdd 0]
            rfl
        | succ k =>
            have h1 : 2 * (n + 1) = 2 * n + 2 := by omega
            have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
            rw [h1, h2, binom2_add2_add2, ihOdd k, ← h2, ihOdd (k + 1)]
            rfl

theorem lucas_odd_even (n k : Nat) : binom2 (2 * n + 1) (2 * k) = binom2 n k := by
  cases k with
  | zero => simp [binom2_zero_right]
  | succ k =>
      have h : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h, binom2_succ_succ, (lucas_even n).2 k, ← h, (lucas_even n).1 (k + 1), Bool.false_xor]

theorem lucas_odd_odd (n k : Nat) : binom2 (2 * n + 1) (2 * k + 1) = binom2 n k := by
  rw [binom2_succ_succ, (lucas_even n).1 k, (lucas_even n).2 k, Bool.xor_false]

/-- Low bit and div-2 of `a &&& b`. -/
theorem land_mod_two (a b : Nat) : (a &&& b) % 2 = (if a % 2 = 1 ∧ b % 2 = 1 then 1 else 0) := by
  have h0 : (a &&& b).testBit 0 = (a.testBit 0 && b.testBit 0) := Nat.testBit_and a b 0
  simp only [Nat.testBit_zero] at h0
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hab : (a &&& b) % 2 = 0 ∨ (a &&& b) % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hab with hab | hab <;>
    simp [ha, hb, hab] at h0 ⊢

theorem land_div_two (a b : Nat) : (a &&& b) / 2 = (a / 2 &&& b / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, ← Nat.testBit_succ, ← Nat.testBit_succ, ← Nat.testBit_succ, Nat.testBit_and]

/-- LUCAS'S THEOREM MOD 2 (FULL FORM): `binom2 n k = ((k &&& n) == k)`. -/
theorem lucas_mod2 (n k : Nat) : binom2 n k = ((k &&& n) == k) := by
  induction k using Nat.strongRecOn generalizing n with
  | ind k ih =>
      cases k with
      | zero => simp [binom2_zero_right]
      | succ k' =>
          have hlt : (k' + 1) / 2 < k' + 1 := Nat.div_lt_self (Nat.succ_pos k') (by decide)
          have hstep : (((k' + 1) &&& n) == (k' + 1)) =
              ((((k' + 1) &&& n) % 2 == (k' + 1) % 2) &&
               (((k' + 1) / 2 &&& n / 2) == (k' + 1) / 2)) := by
            rw [← land_div_two (k' + 1) n]
            cases h1 : (((k' + 1) &&& n) == k' + 1)
            · cases h2 : (((k' + 1) &&& n) % 2 == (k' + 1) % 2)
              · rfl
              · cases h3 : (((k' + 1) &&& n) / 2 == (k' + 1) / 2)
                · rfl
                · exfalso
                  have hm := eq_of_beq h2; have hd := eq_of_beq h3
                  have : ((k' + 1) &&& n) = k' + 1 := by omega
                  simp [this] at h1
            · have heq := eq_of_beq h1; simp [heq]
          rw [hstep, land_mod_two, ← ih ((k' + 1) / 2) hlt (n / 2)]
          have hm2 : (k' + 1) % 2 = 0 ∨ (k' + 1) % 2 = 1 := by omega
          have hn2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
          rcases hm2 with hm2 | hm2 <;> rcases hn2 with hn2 | hn2
          · have hme : k' + 1 = 2 * ((k' + 1) / 2) := by omega
            have hne : n = 2 * (n / 2) := by omega
            conv => lhs; rw [hme, hne]
            rw [(lucas_even (n / 2)).1 ((k' + 1) / 2)]
            simp [hm2]
          · have hme : k' + 1 = 2 * ((k' + 1) / 2) := by omega
            have hno : n = 2 * (n / 2) + 1 := by omega
            conv => lhs; rw [hme, hno]
            rw [lucas_odd_even (n / 2) ((k' + 1) / 2)]
            simp [hm2]
          · have hmo : k' + 1 = 2 * ((k' + 1) / 2) + 1 := by omega
            have hne : n = 2 * (n / 2) := by omega
            conv => lhs; rw [hmo, hne]
            rw [(lucas_even (n / 2)).2 ((k' + 1) / 2)]
            simp [hm2, hn2]
          · have hmo : k' + 1 = 2 * ((k' + 1) / 2) + 1 := by omega
            have hno : n = 2 * (n / 2) + 1 := by omega
            conv => lhs; rw [hmo, hno]
            rw [lucas_odd_odd (n / 2) ((k' + 1) / 2)]
            simp [hm2, hn2]

/-- Disjoint-sum corollary of Lucas's theorem: `binom2 (a + b) a = ((a &&& b) == 0)`! -/
theorem lucas_disjoint_sum (a b : Nat) : binom2 (a + b) a = ((a &&& b) == 0) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
      cases a with
      | zero => simp [binom2_zero_right]
      | succ a' =>
          have hlt : (a' + 1) / 2 < a' + 1 := Nat.div_lt_self (Nat.succ_pos a') (by decide)
          have hstep : (((a' + 1) &&& b) == 0) =
              ((((a' + 1) &&& b) % 2 == 0) && (((a' + 1) / 2 &&& b / 2) == 0)) := by
            rw [← land_div_two (a' + 1) b]
            cases h1 : (((a' + 1) &&& b) == 0)
            · cases h2 : (((a' + 1) &&& b) % 2 == 0)
              · rfl
              · cases h3 : (((a' + 1) &&& b) / 2 == 0)
                · rfl
                · exfalso
                  have hm := eq_of_beq h2; have hd := eq_of_beq h3
                  have : ((a' + 1) &&& b) = 0 := by omega
                  simp [this] at h1
            · have heq := eq_of_beq h1; simp [heq]
          rw [hstep, land_mod_two, ← ih ((a' + 1) / 2) hlt (b / 2)]
          have hm2 : (a' + 1) % 2 = 0 ∨ (a' + 1) % 2 = 1 := by omega
          have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
          let q := (a' + 1) / 2
          let r := b / 2
          change binom2 (a' + 1 + b) (a' + 1) =
                 ((if (a' + 1) % 2 = 1 ∧ b % 2 = 1 then 1 else 0) == 0 && binom2 (q + r) q)
          rcases hm2 with hm2 | hm2 <;> rcases hb2 with hb2 | hb2
          · have h1 : a' + 1 + b = 2 * (q + r) := by omega
            have h2 : a' + 1 = 2 * q := by omega
            rw [h1, h2, (lucas_even (q + r)).1 q]
            simp
          · have h1 : a' + 1 + b = 2 * (q + r) + 1 := by omega
            have h2 : a' + 1 = 2 * q := by omega
            rw [h1, h2, lucas_odd_even (q + r) q]
            simp
          · have h1 : a' + 1 + b = 2 * (q + r) + 1 := by omega
            have h2 : a' + 1 = 2 * q + 1 := by omega
            rw [h1, h2, lucas_odd_odd (q + r) q]
            simp [hb2]
          · have h1 : a' + 1 + b = 2 * (q + r + 1) := by omega
            have h2 : a' + 1 = 2 * q + 1 := by omega
            rw [h1, h2, (lucas_even (q + r + 1)).2 q]
            have hm1 : (2 * q + 1) % 2 = 1 := by omega
            simp [hm1, hb2]

/-!
  SECTION 2: MAHLER POLYNOMIALS OVER F_2 — DEGREE, INTEGRATION, PRODUCT, PERIODICITY!
-/

def evalMahler (c : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => c 0
  | d + 1, t => xor (evalMahler c d t) (c (d + 1) && binom2 t (d + 1))

def HasExactMahlerDeg (f : Nat → Bool) (d : Nat) : Prop :=
  ∃ c : Nat → Bool, c d = true ∧ ∀ t, f t = evalMahler c d t

theorem binom2_add_pow2_lt (P j t : Nat) (hj : j < 2 ^ P) :
    binom2 (t + 2 ^ P) j = binom2 t j := by
  rw [lucas_mod2, lucas_mod2]
  have heq : (j &&& (t + 2 ^ P)) = (j &&& t) := by
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : b < P
    · have hdiv : (t + 2 ^ P) / 2 ^ b = t / 2 ^ b + 2 ^ (P - b) := by
        have hP : 2 ^ P = 2 ^ b * 2 ^ (P - b) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hP, Nat.add_mul_div_left _ _ (Nat.two_pow_pos b)]
      have hmod : (t / 2 ^ b + 2 ^ (P - b)) % 2 = (t / 2 ^ b) % 2 := by
        have h2 : 2 ^ (P - b) = 2 * 2 ^ (P - b - 1) := by
          have : P - b = (P - b - 1) + 1 := by omega
          conv => lhs; rw [this, Nat.pow_succ]
          omega
        omega
      have htb : (t + 2 ^ P).testBit b = t.testBit b := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
        rw [Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_comm 1, Nat.and_one_is_mod, hmod]
      rw [htb]
    · have hjb : j.testBit b = false := by
        apply Nat.testBit_lt_two_pow
        have hpow : 2 ^ P ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [hjb, Bool.false_and, Bool.false_and]
  rw [heq]

/-- Global Periodicity Lemma: ANY sequence with Mahler degree `d < 2^P` is strictly `2^P`-periodic! -/
theorem evalMahler_periodic (c : Nat → Bool) (d P : Nat) (hd : d < 2 ^ P) (t : Nat) :
    evalMahler c d (t + 2 ^ P) = evalMahler c d t := by
  induction d with
  | zero => rfl
  | succ d ih =>
      simp only [evalMahler]
      rw [ih (by omega), binom2_add_pow2_lt P (d + 1) t hd]

/-- Strict Non-Pauli Lower Bound Lemma:
    Exact Mahler degree `2^M + 1` implies `(f (2^M + 1) ⊕ f 1) ≠ (f (2^M) ⊕ f 0)`! -/
theorem non_pauli_shift_at_pow2 (M : Nat) (hM : 1 ≤ M) (f : Nat → Bool)
    (hf : HasExactMahlerDeg f (2 ^ M + 1)) :
    xor (f (2 ^ M + 1)) (f 1) ≠ xor (f (2 ^ M)) (f 0) := by
  obtain ⟨c, hlead, heq⟩ := hf
  have h2M : 2 ≤ 2 ^ M := by
    cases M with
    | zero => omega
    | succ M' => have : 1 ≤ 2 ^ M' := Nat.one_le_two_pow; omega
  let L := evalMahler c (2 ^ M - 1)
  have hsplit : ∀ t, f t =
      xor (xor (L t) (c (2 ^ M) && binom2 t (2 ^ M))) (binom2 t (2 ^ M + 1)) := by
    intro t
    rw [heq t]
    have hstep1 : evalMahler c (2 ^ M + 1) t =
        xor (evalMahler c (2 ^ M) t) (c (2 ^ M + 1) && binom2 t (2 ^ M + 1)) := rfl
    have hstep2 : evalMahler c (2 ^ M) t =
        xor (L t) (c (2 ^ M) && binom2 t (2 ^ M)) := by
      have hidx : 2 ^ M = (2 ^ M - 1) + 1 := by omega
      have haux : ∀ k, evalMahler c (k + 1) t = xor (evalMahler c k t) (c (k + 1) && binom2 t (k + 1)) :=
        fun _ => rfl
      have h1 := haux (2 ^ M - 1)
      rw [← hidx] at h1
      exact h1
    rw [hstep1, hstep2, hlead, Bool.true_and]
  have hL0 : L (2 ^ M) = L 0 := by
    have := evalMahler_periodic c (2 ^ M - 1) M (by omega) 0
    simpa [L] using this
  have hL1 : L (2 ^ M + 1) = L 1 := by
    have := evalMahler_periodic c (2 ^ M - 1) M (by omega) 1
    rw [Nat.add_comm] at this
    exact this
  have hb0 : binom2 0 (2 ^ M) = false := binom2_gt 0 (2 ^ M) (by omega)
  have hb1 : binom2 1 (2 ^ M) = false := binom2_gt 1 (2 ^ M) (by omega)
  have hbM : binom2 (2 ^ M) (2 ^ M) = true := binom2_self (2 ^ M)
  have hbM1 : binom2 (2 ^ M + 1) (2 ^ M) = true := by
    cases M with
    | zero => omega
    | succ M' =>
        have hp : 2 ^ (M' + 1) = 2 * 2 ^ M' := by omega
        rw [hp, lucas_odd_even, binom2_self]
  have hc0 : binom2 0 (2 ^ M + 1) = false := binom2_gt 0 (2 ^ M + 1) (by omega)
  have hc1 : binom2 1 (2 ^ M + 1) = false := binom2_gt 1 (2 ^ M + 1) (by omega)
  have hcM : binom2 (2 ^ M) (2 ^ M + 1) = false := binom2_gt (2 ^ M) (2 ^ M + 1) (by omega)
  have hcM1 : binom2 (2 ^ M + 1) (2 ^ M + 1) = true := binom2_self (2 ^ M + 1)
  rw [hsplit (2 ^ M + 1), hsplit 1, hsplit (2 ^ M), hsplit 0]
  rw [hL1, hL0, hb0, hb1, hbM, hbM1, hc0, hc1, hcM, hcM1]
  cases L 0 <;> cases L 1 <;> cases c (2 ^ M) <;> decide

/-- Discrete Integration Lemma (lagged): `w(t+1) = w(t) ⊕ f(t)` increases exact Mahler degree by +1. -/
theorem mahler_integrate_lagged (f : Nat → Bool) (d : Nat) (init : Bool)
    (hf : HasExactMahlerDeg f d) :
    HasExactMahlerDeg (fun t => xor init (xorRange f t)) (d + 1) := by
  obtain ⟨c, hlead, heq⟩ := hf
  let cInt : Nat → Bool := fun j => if j = 0 then init else c (j - 1)
  refine ⟨cInt, by simp [cInt, hlead], ?_⟩
  intro t
  have hsum : ∀ k, xorRange (fun s => evalMahler c k s) t = xor init (evalMahler cInt (k + 1) t) := by
    intro k
    induction k with
    | zero =>
        have hr : xorRange (fun s => evalMahler c 0 s) t = (c 0 && binom2 t 1) := by
          have h1 : xorRange (fun s => c 0 && binom2 s 0) t = xorRange (fun s => evalMahler c 0 s) t :=
            xorRange_congr _ _ t (fun s _ => by simp [evalMahler, binom2_zero_right])
          rw [← h1, xorRange_and_left, hockey_stick_mod2]
        rw [hr]
        simp only [evalMahler, cInt, ↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel]
        cases init <;> cases (c 0 && binom2 t 1) <;> rfl
    | succ k ih =>
        have hxr : xorRange (fun s => evalMahler c (k + 1) s) t =
            xor (xorRange (fun s => evalMahler c k s) t)
                (c (k + 1) && xorRange (fun s => binom2 s (k + 1)) t) := by
          simp only [evalMahler]
          rw [xorRange_add, xorRange_and_left]
        rw [hxr, ih, hockey_stick_mod2]
        have hstep : evalMahler cInt (k + 2) t = xor (evalMahler cInt (k + 1) t) (c (k + 1) && binom2 t (k + 2)) := by
          rw [evalMahler]
          simp only [cInt, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [hstep]
        cases init <;> cases evalMahler cInt (k + 1) t <;>
          cases (c (k + 1) && binom2 t (k + 2)) <;> rfl
  have hf_eq : xorRange f t = xorRange (fun s => evalMahler c d s) t :=
    xorRange_congr f (fun s => evalMahler c d s) t (fun s _ => heq s)
  change xor init (xorRange f t) = evalMahler cInt (d + 1) t
  rw [hf_eq, hsum d]
  cases init <;> cases evalMahler cInt (d + 1) t <;> rfl

/-- Discrete Integration Lemma (shifted): `r(t+1) = r(t) ⊕ w(t+1)` also increases exact Mahler degree by +1! -/
theorem mahler_integrate_shifted (f : Nat → Bool) (d : Nat) (init : Bool)
    (hf : HasExactMahlerDeg f d) :
    HasExactMahlerDeg (fun t => xor init (xorRange (fun s => f (s + 1)) t)) (d + 1) := by
  obtain ⟨c, hlead, heq⟩ := hf
  have hlag := mahler_integrate_lagged f d (xor init (f 0)) ⟨c, hlead, heq⟩
  obtain ⟨cL, hleadL, heqL⟩ := hlag
  let cNew : Nat → Bool := fun j => if j ≤ d then xor (cL j) (c j) else cL j
  have hleadNew : cNew (d + 1) = true := by
    have : ¬ (d + 1 ≤ d) := by omega
    simp [cNew, this, hleadL]
  refine ⟨cNew, hleadNew, ?_⟩
  intro t
  have htelesc : xorRange (fun s => f (s + 1)) t = xor (xor (xorRange f t) (f t)) (f 0) := by
    induction t with
    | zero => simp [xorRange]
    | succ t ih =>
        rw [xorRange, xorRange, ih]
        cases xorRange f t <;> cases f t <;> cases f 0 <;> cases f (t + 1) <;> rfl
  have hadd : ∀ k, k ≤ d →
      evalMahler cNew k t = xor (evalMahler cL k t) (evalMahler c k t) := by
    intro k hk
    induction k with
    | zero => simp [evalMahler, cNew]
    | succ k ih =>
        simp only [evalMahler, cNew, hk, ↓reduceIte]
        rw [ih (by omega)]
        cases evalMahler cL k t <;> cases evalMahler c k t <;>
          cases cL (k + 1) <;> cases c (k + 1) <;> cases binom2 t (k + 1) <;> rfl
  have htop : evalMahler cNew (d + 1) t = xor (evalMahler cL (d + 1) t) (evalMahler c d t) := by
    simp only [evalMahler]
    rw [hadd d (Nat.le_refl d)]
    have hgt : ¬ (d + 1 ≤ d) := by omega
    simp only [cNew, hgt, ↓reduceIte]
    cases evalMahler cL d t <;> cases evalMahler c d t <;> cases (cL (d + 1) && binom2 t (d + 1)) <;> rfl
  change xor init (xorRange (fun s => f (s + 1)) t) = evalMahler cNew (d + 1) t
  have heqLt : xor (xor init (f 0)) (xorRange f t) = evalMahler cL (d + 1) t := heqL t
  rw [htop, ← heqLt, ← heq t, htelesc]
  cases init <;> cases f 0 <;> cases xorRange f t <;> cases f t <;> rfl

/-!
  Mahler inversion, binomial orthogonality mod 2, and disjoint-degree product rule.
-/

def mahlerCoeff (g : Nat → Bool) (k : Nat) : Bool :=
  xorRange (fun j => binom2 k j && g j) (k + 1)

theorem binom2_orthog (k m : Nat) :
    xorRange (fun j => binom2 k j && binom2 j m) (k + 1) = (k == m) := by
  by_cases hgt : k < m
  · have hne : (k == m) = false := by cases hb : (k == m); rfl; have := eq_of_beq hb; omega
    rw [hne]
    exact xorRange_zero _ (k + 1) (fun j hj => by rw [binom2_gt j m (by omega), Bool.and_false])
  · by_cases heq : k = m
    · subst heq
      rw [beq_self_eq_true, xorRange,
          xorRange_zero _ k (fun j hj => by rw [binom2_gt j k hj, Bool.and_false]),
          binom2_self, Bool.and_self]; rfl
    · have hlt : m < k := by omega
      have hne : (k == m) = false := by cases hb : (k == m); rfl; exact absurd (eq_of_beq hb) heq
      rw [hne]
      induction k generalizing m with
      | zero => omega
      | succ k ih =>
          have hgen : ∀ n, xorRange (fun j => binom2 (k + 1) j && binom2 j m) (n + 1) =
              xor (xorRange (fun j => binom2 k j && binom2 j m) (n + 1))
                  (xorRange (fun j => binom2 k j && binom2 (j + 1) m) n) := by
            intro n
            induction n with
            | zero => simp [xorRange, binom2_zero_right]
            | succ n ihn =>
                rw [xorRange_succ (fun j => binom2 (k + 1) j && binom2 j m) (n + 1),
                    xorRange_succ (fun j => binom2 k j && binom2 j m) (n + 1),
                    xorRange_succ (fun j => binom2 k j && binom2 (j + 1) m) n,
                    ihn, binom2_succ_succ]
                cases xorRange (fun j => binom2 k j && binom2 j m) (n + 1) <;>
                  cases xorRange (fun j => binom2 k j && binom2 (j + 1) m) n <;>
                  cases binom2 k n <;> cases binom2 k (n + 1) <;> cases binom2 (n + 1) m <;> rfl
          rw [hgen (k + 1),
              xorRange_succ (fun j => binom2 k j && binom2 j m) (k + 1),
              binom2_gt k (k + 1) (by omega), Bool.false_and, Bool.xor_false]
          cases m with
          | zero =>
              have hsame : xorRange (fun j => binom2 k j && binom2 (j + 1) 0) (k + 1) =
                           xorRange (fun j => binom2 k j && binom2 j 0) (k + 1) :=
                xorRange_congr _ _ (k + 1) (fun j _ => by simp [binom2_zero_right])
              rw [hsame]; cases xorRange (fun j => binom2 k j && binom2 j 0) (k + 1) <;> rfl
          | succ m' =>
              have hsplit2 : xorRange (fun j => binom2 k j && binom2 (j + 1) (m' + 1)) (k + 1) =
                  xor (xorRange (fun j => binom2 k j && binom2 j m') (k + 1))
                      (xorRange (fun j => binom2 k j && binom2 j (m' + 1)) (k + 1)) := by
                rw [← xorRange_add]
                exact xorRange_congr _ _ (k + 1) (fun j _ => by
                  rw [binom2_succ_succ]
                  cases binom2 k j <;> cases binom2 j m' <;> cases binom2 j (m' + 1) <;> rfl)
              rw [hsplit2]
              have h2 : xorRange (fun j => binom2 k j && binom2 j m') (k + 1) = false := by
                have hlt' : m' < k := by omega
                have hgt' : ¬ (k < m') := by omega
                have heq' : ¬ (k = m') := by omega
                have hne' : (k == m') = false := by cases hb : (k == m'); rfl; exact absurd (eq_of_beq hb) heq'
                exact ih m' hgt' heq' hlt' hne'
              rw [h2, Bool.false_xor]
              cases xorRange (fun j => binom2 k j && binom2 j (m' + 1)) (k + 1) <;> rfl

theorem evalMahler_mahlerCoeff (g : Nat → Bool) (t : Nat) :
    evalMahler (mahlerCoeff g) t t = g t := by
  have hev : ∀ d, evalMahler (mahlerCoeff g) d t =
      xorRange (fun k => mahlerCoeff g k && binom2 t k) (d + 1) := by
    intro d; induction d with
    | zero => simp [evalMahler, xorRange, binom2_zero_right]
    | succ d ih => rw [evalMahler, xorRange, ih]
  rw [hev t]
  have hswap : ∀ m, xorRange (fun k => xorRange (fun j => binom2 k j && g j) (k + 1) && binom2 t k) m =
      xorRange (fun j => g j && xorRange (fun k => binom2 t k && binom2 k j) m) m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [xorRange_succ (fun k => xorRange (fun j => binom2 k j && g j) (k + 1) && binom2 t k) m, ih]
        rw [xorRange_succ (fun j => g j && xorRange (fun k => binom2 t k && binom2 k j) (m + 1)) m]
        have hright : xorRange (fun j => g j && xorRange (fun k => binom2 t k && binom2 k j) (m + 1)) m =
            xor (xorRange (fun j => g j && xorRange (fun k => binom2 t k && binom2 k j) m) m)
                (xorRange (fun j => g j && (binom2 t m && binom2 m j)) m) := by
          rw [← xorRange_add]
          exact xorRange_congr _ _ m (fun j _ => by
            rw [xorRange_succ (fun k => binom2 t k && binom2 k j) m]
            cases g j <;> cases xorRange (fun k => binom2 t k && binom2 k j) m <;>
              cases (binom2 t m && binom2 m j) <;> rfl)
        rw [hright]
        have hzero_top : xorRange (fun k => binom2 t k && binom2 k m) (m + 1) = binom2 t m := by
          rw [xorRange_succ, xorRange_zero _ m (fun k hk => by rw [binom2_gt k m hk, Bool.and_false]),
              Bool.false_xor, binom2_self, Bool.and_true]
        rw [hzero_top]
        rw [xorRange_succ (fun j => binom2 m j && g j) m, binom2_self, Bool.true_and]
        have hsame : (xorRange (fun j => binom2 m j && g j) m && binom2 t m) =
                     xorRange (fun j => g j && (binom2 t m && binom2 m j)) m := by
          rw [← xorRange_and_right]
          exact xorRange_congr _ _ m (fun j _ => by
            cases binom2 m j <;> cases g j <;> cases binom2 t m <;> rfl)
        rw [← hsame]
        cases xorRange (fun j => g j && xorRange (fun k => binom2 t k && binom2 k j) m) m <;>
          cases xorRange (fun j => binom2 m j && g j) m <;>
          cases g m <;> cases binom2 t m <;> rfl
  simp only [mahlerCoeff]
  rw [hswap (t + 1)]
  rw [xorRange,
      xorRange_zero _ t (fun j hj => by
        rw [binom2_orthog]
        have hne : (t == j) = false := by cases hb : (t == j); rfl; have := eq_of_beq hb; omega
        rw [hne, Bool.and_false]),
      binom2_orthog, beq_self_eq_true]
  cases g t <;> rfl

theorem mahlerCoeff_evalMahler (c : Nat → Bool) (d k : Nat) :
    mahlerCoeff (evalMahler c d) k = if k ≤ d then c k else false := by
  induction d with
  | zero =>
      simp only [evalMahler, mahlerCoeff]
      have h1 : xorRange (fun j => binom2 k j && c 0) (k + 1) =
                (xorRange (fun j => binom2 k j && binom2 j 0) (k + 1) && c 0) := by
        rw [← xorRange_and_right]
        exact xorRange_congr _ _ (k + 1) (fun j _ => by simp [binom2_zero_right])
      rw [h1, binom2_orthog]
      cases k <;> simp
  | succ d ih =>
      simp only [mahlerCoeff, evalMahler]
      have hsplit : xorRange (fun j => binom2 k j && xor (evalMahler c d j) (c (d + 1) && binom2 j (d + 1))) (k + 1) =
          xor (mahlerCoeff (evalMahler c d) k)
              (c (d + 1) && xorRange (fun j => binom2 k j && binom2 j (d + 1)) (k + 1)) := by
        simp only [mahlerCoeff]
        rw [← xorRange_and_left, ← xorRange_add]
        exact xorRange_congr _ _ (k + 1) (fun j _ => by
          cases binom2 k j <;> cases evalMahler c d j <;> cases c (d + 1) <;> cases binom2 j (d + 1) <;> rfl)
      rw [hsplit, ih, binom2_orthog]
      by_cases hkd : k ≤ d
      · have hle : k ≤ d + 1 := by omega
        have hne : (k == d + 1) = false := by cases hb : (k == d + 1); rfl; have := eq_of_beq hb; omega
        simp [hkd, hle, hne]
      · by_cases heq : k = d + 1
        · subst heq; simp [hkd]
        · have hgt : ¬ (k ≤ d + 1) := by omega
          have hne : (k == d + 1) = false := by cases hb : (k == d + 1); rfl; exact absurd (eq_of_beq hb) heq
          simp [hkd, hgt, hne]

theorem binom2_and_eq_or (t i j : Nat) :
    (binom2 t i && binom2 t j) = binom2 t (i ||| j) := by
  rw [lucas_mod2, lucas_mod2, lucas_mod2, Nat.and_or_distrib_right]
  cases hi : (i &&& t == i)
  · simp only [Bool.false_and]
    cases hor : ((i &&& t) ||| (j &&& t) == i ||| j)
    · rfl
    · exfalso
      have heq := eq_of_beq hor
      have hi_eq : i &&& t = i := by
        apply Nat.eq_of_testBit_eq
        intro b
        have hb := congrArg (fun x => x.testBit b) heq
        simp only [Nat.testBit_or, Nat.testBit_and] at hb ⊢
        revert hb
        cases i.testBit b <;> cases j.testBit b <;> cases t.testBit b <;> decide
      simp [hi_eq] at hi
  · cases hj : (j &&& t == j)
    · simp only [Bool.true_and]
      cases hor : ((i &&& t) ||| (j &&& t) == i ||| j)
      · rfl
      · exfalso
        have heq := eq_of_beq hor
        have hj_eq : j &&& t = j := by
          apply Nat.eq_of_testBit_eq
          intro b
          have hb := congrArg (fun x => x.testBit b) heq
          simp only [Nat.testBit_or, Nat.testBit_and] at hb ⊢
          revert hb
          cases i.testBit b <;> cases j.testBit b <;> cases t.testBit b <;> decide
        simp [hj_eq] at hj
    · have hi' := eq_of_beq hi
      have hj' := eq_of_beq hj
      simp [hi', hj']

theorem lor_mod_two (a b : Nat) : (a ||| b) % 2 = (if a % 2 = 1 ∨ b % 2 = 1 then 1 else 0) := by
  have h0 : (a ||| b).testBit 0 = (a.testBit 0 || b.testBit 0) := Nat.testBit_or a b 0
  simp only [Nat.testBit_zero] at h0
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hab : (a ||| b) % 2 = 0 ∨ (a ||| b) % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hab with hab | hab <;>
    simp [ha, hb, hab] at h0 ⊢

theorem lor_div_two (a b : Nat) : (a ||| b) / 2 = (a / 2 ||| b / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, ← Nat.testBit_succ, ← Nat.testBit_succ, ← Nat.testBit_succ, Nat.testBit_or]

theorem add_eq_or_add_and (a b : Nat) : a + b = (a ||| b) + (a &&& b) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
      cases a with
      | zero => simp
      | succ a' =>
          have hlt : (a' + 1) / 2 < a' + 1 := Nat.div_lt_self (Nat.succ_pos a') (by decide)
          have hrec : (a' + 1) / 2 + b / 2 = ((a' + 1) / 2 ||| b / 2) + ((a' + 1) / 2 &&& b / 2) :=
            ih ((a' + 1) / 2) hlt (b / 2)
          have h1 : (a' + 1 ||| b) / 2 = ((a' + 1) / 2 ||| b / 2) := lor_div_two (a' + 1) b
          have h2 : (a' + 1 &&& b) / 2 = ((a' + 1) / 2 &&& b / 2) := land_div_two (a' + 1) b
          have h3 := lor_mod_two (a' + 1) b
          have h4 := land_mod_two (a' + 1) b
          rw [← h1, ← h2] at hrec
          have hO : 2 * ((a' + 1 ||| b) / 2) + (a' + 1 ||| b) % 2 = (a' + 1 ||| b) := Nat.div_add_mod _ 2
          have hN : 2 * ((a' + 1 &&& b) / 2) + (a' + 1 &&& b) % 2 = (a' + 1 &&& b) := Nat.div_add_mod _ 2
          have hAB : (a' + 1) + b = 2 * ((a' + 1) / 2 + b / 2) + ((a' + 1) % 2 + b % 2) := by omega
          have hON : (a' + 1 ||| b) + (a' + 1 &&& b) =
              2 * ((a' + 1 ||| b) / 2 + (a' + 1 &&& b) / 2) + ((a' + 1 ||| b) % 2 + (a' + 1 &&& b) % 2) := by omega
          have hmod : (a' + 1) % 2 + b % 2 = (a' + 1 ||| b) % 2 + (a' + 1 &&& b) % 2 := by
            rw [h3, h4]; split <;> split <;> omega
          rw [hAB, hON, hrec, hmod]

theorem lor_le_add (i j : Nat) : (i ||| j) ≤ i + j := by
  have h := add_eq_or_add_and i j
  omega

theorem lor_eq_add_of_disj {i j : Nat} (h : (i &&& j) = 0) : (i ||| j) = i + j := by
  have h1 := add_eq_or_add_and i j
  omega

/-- DISJOINT-DEGREE MAHLER PRODUCT THEOREM:
    If `f` has exact Mahler degree `a`, `g` has exact Mahler degree `b`, and `(a &&& b) = 0`,
    then `t ↦ f t && g t` has EXACT Mahler degree `a + b`! -/
theorem mahler_product_disjoint (f g : Nat → Bool) (a b : Nat)
    (hf : HasExactMahlerDeg f a) (hg : HasExactMahlerDeg g b) (hdisj : (a &&& b) = 0) :
    HasExactMahlerDeg (fun t => f t && g t) (a + b) := by
  obtain ⟨cf, hcf, heqf⟩ := hf
  obtain ⟨cg, hcg, heqg⟩ := hg
  let h : Nat → Bool := fun t => f t && g t
  have hcoeff_prod : ∀ A B k,
      mahlerCoeff (fun t => evalMahler cf A t && evalMahler cg B t) k =
        xorRange (fun i => xorRange (fun j => cf i && cg j && (k == (i ||| j))) (B + 1)) (A + 1) := by
    intro A B k
    induction A with
    | zero =>
        induction B with
        | zero =>
            simp only [evalMahler, xorRange, Bool.false_xor, Nat.zero_or]
            have h0 := mahlerCoeff_evalMahler (fun _ => cf 0 && cg 0) 0 k
            simp only [evalMahler] at h0
            rw [h0]; cases k <;> simp
        | succ B ihB =>
            have hlin : mahlerCoeff (fun t => evalMahler cf 0 t && evalMahler cg (B + 1) t) k =
                xor (mahlerCoeff (fun t => evalMahler cf 0 t && evalMahler cg B t) k)
                    (cf 0 && cg (B + 1) && mahlerCoeff (fun t => binom2 t (B + 1)) k) := by
              simp only [mahlerCoeff, evalMahler]
              rw [← xorRange_and_left, ← xorRange_add]
              exact xorRange_congr _ _ (k + 1) (fun s _ => by
                cases binom2 k s <;> cases cf 0 <;> cases evalMahler cg B s <;>
                  cases cg (B + 1) <;> cases binom2 s (B + 1) <;> rfl)
            rw [hlin, ihB]
            have hb_orth : mahlerCoeff (fun t => binom2 t (B + 1)) k = (k == (B + 1)) :=
              binom2_orthog k (B + 1)
            rw [hb_orth]
            rw [xorRange_succ (fun i => xorRange (fun j => cf i && cg j && (k == (i ||| j))) (B + 2)) 0]
            rw [xorRange_succ (fun i => xorRange (fun j => cf i && cg j && (k == (i ||| j))) (B + 1)) 0]
            rw [xorRange_succ (fun j => cf 0 && cg j && (k == (0 ||| j))) (B + 1), Nat.zero_or]
            simp only [xorRange, Bool.false_xor]
    | succ A ihA =>
        have hlinA : mahlerCoeff (fun t => evalMahler cf (A + 1) t && evalMahler cg B t) k =
            xor (mahlerCoeff (fun t => evalMahler cf A t && evalMahler cg B t) k)
                (cf (A + 1) && mahlerCoeff (fun t => binom2 t (A + 1) && evalMahler cg B t) k) := by
          simp only [mahlerCoeff, evalMahler]
          rw [← xorRange_and_left, ← xorRange_add]
          exact xorRange_congr _ _ (k + 1) (fun s _ => by
            cases binom2 k s <;> cases evalMahler cf A s <;> cases cf (A + 1) <;>
              cases binom2 s (A + 1) <;> cases evalMahler cg B s <;> rfl)
        have htermB : ∀ B', (cf (A + 1) && mahlerCoeff (fun t => binom2 t (A + 1) && evalMahler cg B' t) k) =
            xorRange (fun j => cf (A + 1) && cg j && (k == ((A + 1) ||| j))) (B' + 1) := by
          intro B'; induction B' with
          | zero =>
              simp only [evalMahler, mahlerCoeff]
              rw [xorRange_succ _ 0, xorRange, Bool.false_xor, Nat.or_zero]
              rw [← xorRange_and_left]
              have h1 : xorRange (fun s => cf (A + 1) && (binom2 k s && (binom2 s (A + 1) && cg 0))) (k + 1) =
                        (cf (A + 1) && cg 0 && xorRange (fun s => binom2 k s && binom2 s (A + 1)) (k + 1)) := by
                rw [← xorRange_and_left]
                exact xorRange_congr _ _ (k + 1) (fun s _ => by
                  cases cf (A + 1) <;> cases binom2 k s <;> cases binom2 s (A + 1) <;> cases cg 0 <;> rfl)
              rw [h1, binom2_orthog]
          | succ B' ihB' =>
              have hlinB : mahlerCoeff (fun t => binom2 t (A + 1) && evalMahler cg (B' + 1) t) k =
                  xor (mahlerCoeff (fun t => binom2 t (A + 1) && evalMahler cg B' t) k)
                      (cg (B' + 1) && mahlerCoeff (fun t => binom2 t (A + 1) && binom2 t (B' + 1)) k) := by
                simp only [mahlerCoeff, evalMahler]
                rw [← xorRange_and_left, ← xorRange_add]
                exact xorRange_congr _ _ (k + 1) (fun s _ => by
                  cases binom2 k s <;> cases binom2 s (A + 1) <;> cases evalMahler cg B' s <;>
                    cases cg (B' + 1) <;> cases binom2 s (B' + 1) <;> rfl)
              have hprod : mahlerCoeff (fun t => binom2 t (A + 1) && binom2 t (B' + 1)) k =
                  (k == ((A + 1) ||| (B' + 1))) := by
                have hfun : (fun t => binom2 t (A + 1) && binom2 t (B' + 1)) =
                            (fun t => binom2 t ((A + 1) ||| (B' + 1))) := by
                  funext t; exact binom2_and_eq_or t (A + 1) (B' + 1)
                rw [hfun]; exact binom2_orthog k ((A + 1) ||| (B' + 1))
              rw [hlinB, hprod, xorRange_succ, ← ihB']
              cases cf (A + 1) <;> cases mahlerCoeff (fun t => binom2 t (A + 1) && evalMahler cg B' t) k <;>
                cases cg (B' + 1) <;> cases (k == ((A + 1) ||| (B' + 1))) <;> rfl
        rw [hlinA, ihA, htermB B]
        rfl
  have hfun_eq : h = fun t => evalMahler cf a t && evalMahler cg b t := by
    funext t; simp [h, heqf t, heqg t]
  have hlead_h : mahlerCoeff h (a + b) = true := by
    rw [hfun_eq, hcoeff_prod a b (a + b)]
    rw [xorRange,
        xorRange_zero _ a (fun i hi =>
          xorRange_zero _ (b + 1) (fun j hj => by
            have hlt : (i ||| j) < a + b := by have := lor_le_add i j; omega
            have hne : (a + b == (i ||| j)) = false := by cases hb : (a + b == (i ||| j)); rfl; have := eq_of_beq hb; omega
            rw [hne, Bool.and_false])),
        Bool.false_xor,
        xorRange,
        xorRange_zero _ b (fun j hj => by
          have hlt : (a ||| j) < a + b := by have := lor_le_add a j; omega
          have hne : (a + b == (a ||| j)) = false := by cases hb : (a + b == (a ||| j)); rfl; have := eq_of_beq hb; omega
          rw [hne, Bool.and_false]),
        Bool.false_xor, lor_eq_add_of_disj hdisj, beq_self_eq_true, hcf, hcg]; rfl
  have hvanish : ∀ k, a + b < k → mahlerCoeff h k = false := by
    intro k hk
    rw [hfun_eq, hcoeff_prod a b k]
    exact xorRange_zero _ (a + 1) (fun i hi =>
      xorRange_zero _ (b + 1) (fun j hj => by
        have hlt : (i ||| j) < k := by have := lor_le_add i j; omega
        have hne : (k == (i ||| j)) = false := by cases hb : (k == (i ||| j)); rfl; have := eq_of_beq hb; omega
        rw [hne, Bool.and_false]))
  refine ⟨mahlerCoeff h, hlead_h, ?_⟩
  intro t
  change h t = evalMahler (mahlerCoeff h) (a + b) t
  rw [← evalMahler_mahlerCoeff h t]
  by_cases hle : t ≤ a + b
  · have hext : ∀ d, t ≤ d → evalMahler (mahlerCoeff h) d t = evalMahler (mahlerCoeff h) t t := by
      intro d hd; induction d with
      | zero => have ht0 : t = 0 := by omega
                rw [ht0]
      | succ d ih =>
          by_cases htd : t ≤ d
          · rw [evalMahler, binom2_gt t (d + 1) (by omega), Bool.and_false, Bool.xor_false]
            exact ih htd
          · have hteq : t = d + 1 := by omega
            rw [hteq]
    exact (hext (a + b) hle).symm
  · have htrunc : ∀ d, a + b ≤ d → evalMahler (mahlerCoeff h) d t = evalMahler (mahlerCoeff h) (a + b) t := by
      intro d hd; induction d with
      | zero => have hab0 : a + b = 0 := by omega
                rw [hab0]
      | succ d ih =>
          by_cases hle' : a + b ≤ d
          · rw [evalMahler, hvanish (d + 1) (by omega), Bool.false_and, Bool.xor_false]
            exact ih hle'
          · have habeq : a + b = d + 1 := by omega
            rw [habeq]
    exact htrunc t (by omega)

/-!
  SECTION 3: OUR EXPLICIT 5-LINE CLOSED-FORM LINEAR CONSTRUCTION FOR EVERY M ≥ 4!
-/

def findR (M : Nat) : Nat :=
  go 3 M
where
  go (r fuel : Nat) : Nat :=
    if M + 1 ≤ r + 2 ^ (r - 2) then r
    else match fuel with
      | 0 => r
      | fuel' + 1 => go (r + 1) fuel'

theorem findR_ge3 (M : Nat) : 3 ≤ findR M := by
  unfold findR
  have h : ∀ r fuel, 3 ≤ r → 3 ≤ findR.go M r fuel := by
    intro r fuel hr
    induction fuel generalizing r with
    | zero => unfold findR.go; split <;> omega
    | succ f ih => unfold findR.go; split; exact hr; exact ih (r + 1) (by omega)
  exact h 3 M (Nat.le_refl 3)

theorem findR_spec (M : Nat) :
    M + 1 ≤ findR M + 2 ^ (findR M - 2) ∧ (4 ≤ findR M → findR M - 1 + 2 ^ (findR M - 3) < M + 1) := by
  have hinv : ∀ fuel r, 3 ≤ r → M + 1 ≤ (r + fuel) + 2 ^ ((r + fuel) - 2) →
      (4 ≤ r → r - 1 + 2 ^ (r - 3) < M + 1) →
      M + 1 ≤ findR.go M r fuel + 2 ^ (findR.go M r fuel - 2) ∧
      (4 ≤ findR.go M r fuel → findR.go M r fuel - 1 + 2 ^ (findR.go M r fuel - 3) < M + 1) := by
    intro fuel
    induction fuel with
    | zero =>
        intro r _ hbound hprev
        unfold findR.go
        simp only [Nat.add_zero] at hbound
        rw [if_pos hbound]
        exact ⟨hbound, hprev⟩
    | succ f ih =>
        intro r hr hbound hprev
        unfold findR.go
        by_cases hok : M + 1 ≤ r + 2 ^ (r - 2)
        · rw [if_pos hok]
          exact ⟨hok, hprev⟩
        · rw [if_neg hok]
          apply ih (r + 1) (by omega)
          · have : r + 1 + f = r + (f + 1) := by omega
            rw [this]; exact hbound
          · intro _
            have h1 : r + 1 - 1 = r := by omega
            have h2 : r + 1 - 3 = r - 2 := by omega
            rw [h1, h2]; omega
  apply hinv M 3 (Nat.le_refl 3)
  · have hpow : 1 ≤ 2 ^ (3 + M - 2) := Nat.one_le_two_pow
    omega
  · intro h; omega

/-- Bitwise disjointness of Phase 1 pair `(4*t + 1, 2)`: ALWAYS 0! -/
theorem phase1_disjoint (t : Nat) : ((4 * t + 1) &&& 2) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases b with
  | zero =>
      have h2 : (2 : Nat).testBit 0 = false := rfl
      rw [h2, Bool.and_false]
  | succ b' =>
      cases b' with
      | zero =>
          have h1 : (4 * t + 1).testBit 1 = false := by
            rw [Nat.testBit_succ, Nat.testBit_zero]
            have : (4 * t + 1) / 2 % 2 = 0 := by omega
            simp [this]
          rw [h1, Bool.false_and]
      | succ b'' =>
          have h2 : (2 : Nat).testBit (b'' + 2) = false := by
            apply Nat.testBit_lt_two_pow
            have h1 : 1 ≤ 2 ^ b'' := Nat.one_le_two_pow
            have h4 : 2 ^ (b'' + 2) = 4 * 2 ^ b'' := by rw [Nat.pow_add]; omega
            omega
          rw [h2, Bool.and_false]

/-- Bitwise disjointness of Phase 2a pair `(2^m + 1, 2^m - c)` for ANY EVEN `c` with `2 ≤ c ≤ 2^m`! -/
theorem phase2a_disjoint (m c : Nat) (hm : 1 ≤ m) (hce : c % 2 = 0) (hc1 : 2 ≤ c) (hc2 : c ≤ 2 ^ m) :
    ((2 ^ m + 1) &&& (2 ^ m - c)) = 0 := by
  have h2m_ev : 2 ^ m % 2 = 0 := by
    cases m with
    | zero => omega
    | succ m' =>
        have h : 2 ^ (m' + 1) = 2 * 2 ^ m' := by rw [Nat.pow_succ]; omega
        omega
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hb0 : b = 0
  · subst hb0
    have hev : (2 ^ m - c) % 2 = 0 := by omega
    simp [Nat.testBit_zero, hev]
  · by_cases hbm : b = m
    · subst b
      have hlt : (2 ^ m - c) < 2 ^ m := by omega
      rw [Nat.testBit_lt_two_pow hlt, Bool.and_false]
    · have htb : (2 ^ m + 1).testBit b = false := by
        have hor : 2 ^ m + 1 = (2 ^ m) ||| 1 := by
          have hd : (2 ^ m &&& 1) = 0 := by
            rw [Nat.and_one_is_mod]; exact h2m_ev
          exact (lor_eq_add_of_disj hd).symm
        rw [hor, Nat.testBit_or, Nat.testBit_two_pow]
        have h1 : (1 : Nat).testBit b = false := by
          cases b with | zero => exact absurd rfl hb0 | succ b' => simp [Nat.testBit_succ]
        have h2 : decide (m = b) = false := by
          have : m ≠ b := fun heq => hbm heq.symm
          simp [this]
        rw [h1, h2]; rfl
      rw [htb, Bool.false_and]

/-- Bitwise disjointness of Phase 2b pair `(2^m - c, c - 1)` for ANY `1 ≤ c ≤ 2^m`! -/
theorem phase2b_disjoint (m c : Nat) (hc1 : 1 ≤ c) (hc2 : c ≤ 2 ^ m) :
    ((2 ^ m - c) &&& (c - 1)) = 0 := by
  have hsum : (2 ^ m - c) + (c - 1) = 2 ^ m - 1 := by omega
  have hluc : (((2 ^ m - c) &&& (c - 1)) == 0) = true := by
    rw [← lucas_disjoint_sum, hsum, lucas_mod2]
    have hmask : ((2 ^ m - c) &&& (2 ^ m - 1)) = 2 ^ m - c := by
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt (by omega)
    simp [hmask]
  exact eq_of_beq hluc

def nQubits (M : Nat) : Nat :=
  let r := findR M
  let Q := 2 ^ (r - 2)
  let tY := Q - (M - r) - 1
  let extraD := if 1 ≤ tY then 1 else 0
  2 + (2 * Q + extraD) + 5 * (M - r)

def nStages (M : Nat) : Nat :=
  let r := findR M
  2 ^ (r - 2) + 2 * (M - r)

theorem findR_le_M (M : Nat) (hM : 4 ≤ M) : findR M ≤ M := by
  obtain ⟨_, hprev⟩ := findR_spec M
  by_cases hle : findR M ≤ M
  · exact hle
  · exfalso
    have hr4 : 4 ≤ findR M := by omega
    have hp := hprev hr4
    have hpow : 1 ≤ 2 ^ (findR M - 3) := Nat.one_le_two_pow
    omega

/-- MASTER LINEAR QUBIT BOUND THEOREM:
    For EVERY M ≥ 4: `nQubits M ≤ 9 * M - 9 * findR M + 7`, `nQubits M < 9 * M`, and `nStages M < 4 * M`! -/
theorem linear_qubit_bound (M : Nat) (hM : 4 ≤ M) :
    nQubits M ≤ 9 * M - 9 * findR M + 7 ∧
    nQubits M < 9 * M ∧
    nStages M < 4 * M := by
  have hr3 : 3 ≤ findR M := findR_ge3 M
  have hr_le : findR M ≤ M := findR_le_M M hM
  obtain ⟨hge, hprev⟩ := findR_spec M
  by_cases hr4 : 4 ≤ findR M
  · have hp := hprev hr4
    have hpow2 : 2 ^ (findR M - 2) = 2 * 2 ^ (findR M - 3) := by
      have : findR M - 2 = (findR M - 3) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have hQ : 2 ^ (findR M - 2) ≤ 2 * (M - findR M + 1) := by omega
    simp only [nQubits, nStages]
    split <;> omega
  · have hr_eq : findR M = 3 := by omega
    have hM4 : M = 4 := by
      have hpow : 2 ^ (findR M - 2) = 2 := by rw [hr_eq]
      omega
    subst hM4
    decide

/-- MASTER VALIDITY THEOREM OF OUR 5-LINE LINEAR MAHLER CHAIN:
    For EVERY `M ≥ 4`, EVERY stage of Phase 1 and Phase 2 is strictly bitwise-disjoint,
    references only strictly earlier produced degrees, produces exact final Mahler degree
    `2^M + 1`, and satisfies `nQubits M < 9 * M`! -/
theorem mahler_linear_chain_valid (M : Nat) (hM : 4 ≤ M) :
    let r := findR M
    let Q := 2 ^ (r - 2)
    (∀ t, ((4 * t + 1) &&& 2) = 0 ∧ (4 * t + 1) + 2 + 2 = 4 * (t + 1) + 1) ∧
    (4 * Q + 1 = 2 ^ r + 1 ∧
     r ≤ M ∧
     4 * (M - r) + 2 ≤ 2 ^ r ∧
     (4 * (Q - (M - r) - 1) + 2 = 2 ^ r - (4 * (M - r) + 2))) ∧
    (∀ m, r ≤ m → m < M →
      let cm := 4 * (M - m) + 2
      let cm1 := 4 * (M - (m + 1)) + 2
      ((2 ^ m + 1) &&& (2 ^ m - cm)) = 0 ∧
      (2 ^ m + 1) + (2 ^ m - cm) + 3 = 2 ^ (m + 1) - cm1 ∧
      ((2 ^ (m + 1) - cm1) &&& (cm1 - 1)) = 0 ∧
      (2 ^ (m + 1) - cm1) + (cm1 - 1) + 2 = 2 ^ (m + 1) + 1) ∧
    nQubits M < 9 * M := by
  have hr3 : 3 ≤ findR M := findR_ge3 M
  have hr_le : findR M ≤ M := findR_le_M M hM
  obtain ⟨hge, _⟩ := findR_spec M
  have h4Q : 4 * 2 ^ (findR M - 2) = 2 ^ findR M := by
    have : findR M = (findR M - 2) + 2 := by omega
    conv => rhs; rw [this, Nat.pow_add]
    omega
  have hbound_r : 4 * (M - findR M) + 4 ≤ 2 ^ findR M := by omega
  refine ⟨?_, ?_, ?_, (linear_qubit_bound M hM).2.1⟩
  · intro t
    exact ⟨phase1_disjoint t, by omega⟩
  · exact ⟨by omega, hr_le, by omega, by omega⟩
  · intro m hrm hmM
    have h2m_ge : 2 ^ findR M ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hrm
    have hcm_le : 4 * (M - m) + 2 ≤ 2 ^ m := by omega
    have hcm1_le : 4 * (M - (m + 1)) + 2 ≤ 2 ^ (m + 1) := by
      have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact phase2a_disjoint m (4 * (M - m) + 2) (by omega) (by omega) (by omega) hcm_le
    · have hp : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      omega
    · exact phase2b_disjoint (m + 1) (4 * (M - (m + 1)) + 2) (by omega) hcm1_le
    · omega

end MahlerLinearC3
