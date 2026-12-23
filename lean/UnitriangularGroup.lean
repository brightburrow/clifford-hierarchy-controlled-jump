/-
  UnitriangularGroup.lean
  Standalone Lean 4 (v4.33.1) formalization (zero Mathlib, zero sorry, zero native_decide).

  Formalizes:
  1. The finite 2-group T_n of strictly lower-unitriangular permutations on F_2^n
     (equivalently, iterated wreath product C_2 ≀ C_2 ≀ ... ≀ C_2, a Sylow 2-subgroup of S_{2^n}).
  2. Exact closure of T_n under identity, composition, inverse, bit-flip Paulis X^a,
     and coherent control C(T_n) ⊆ T_{n+1}.
  3. Constructive 2^n-step T_n-invariant filtration 0 = W_0 ⊂ W_1 ⊂ ... ⊂ W_{2^n} = (F_2^n → Bool)
     such that every h ∈ T_n acts trivially on every quotient W_{j+1} / W_j.
  4. Explicit finite ascending central series of T_n (length 2^n - 1) and of the signed
     Pauli-containing group G_n = C_4 × (F_2^{2^n} ⋊ T_n) ⊇ P_n (length 2^{n+1}), proving
     unconditionally for ALL n ∈ ℕ that every strictly lower-unitriangular permutation π ∈ T_n
     satisfies U_π ∈ C_∞(n) AND C(U_π) ∈ C_∞(n+1).
-/

import AbstractHierarchy

namespace UnitriangularGroup

/-- Recursive representation of strictly lower-unitriangular permutations on n bits. -/
inductive TPerm : Nat → Type
  | nil : TPerm 0
  | cons {n : Nat} (b : Bool) (h0 h1 : TPerm n) : TPerm (n + 1)

/-- Bitstrings of length n matching TPerm. -/
def Bits : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × Bits n

def TPerm.eval : {n : Nat} → TPerm n → Bits n → Bits n
  | 0, .nil, () => ()
  | _ + 1, .cons b h0 h1, (x0, xr) =>
      (xor x0 b, if x0 then h1.eval xr else h0.eval xr)

@[simp] theorem TPerm.eval_nil (x : Bits 0) : TPerm.nil.eval x = () := by
  cases x; rfl

@[simp] theorem TPerm.eval_cons {n : Nat} (b : Bool) (h0 h1 : TPerm n) (x0 : Bool) (xr : Bits n) :
    (TPerm.cons b h0 h1).eval (x0, xr) = (xor x0 b, if x0 then h1.eval xr else h0.eval xr) := rfl

def TPerm.id : (n : Nat) → TPerm n
  | 0 => .nil
  | n + 1 => .cons false (TPerm.id n) (TPerm.id n)

def TPerm.comp : {n : Nat} → TPerm n → TPerm n → TPerm n
  | 0, .nil, .nil => .nil
  | _ + 1, .cons bg g0 g1, .cons bf f0 f1 =>
      .cons (xor bf bg)
            (if bf then TPerm.comp g1 f0 else TPerm.comp g0 f0)
            (if bf then TPerm.comp g0 f1 else TPerm.comp g1 f1)

def TPerm.inv : {n : Nat} → TPerm n → TPerm n
  | 0, .nil => .nil
  | _ + 1, .cons b h0 h1 =>
      .cons b (if b then h1.inv else h0.inv) (if b then h0.inv else h1.inv)

/-- Coherent control C(h) ∈ T_{n+1} of any h ∈ T_n (control on bit 0). -/
def TPerm.ctrl {n : Nat} (h : TPerm n) : TPerm (n + 1) :=
  .cons false (TPerm.id n) h

/-- Pure Pauli bit-flip X^a ∈ T_n for any bitstring a ∈ Bits n. -/
def TPerm.pauliX : {n : Nat} → Bits n → TPerm n
  | 0, () => .nil
  | _ + 1, (a0, ar) => .cons a0 (TPerm.pauliX ar) (TPerm.pauliX ar)

theorem TPerm.eval_id : ∀ {n : Nat} (x : Bits n), (TPerm.id n).eval x = x
  | 0, () => rfl
  | n + 1, (x0, xr) => by
      cases x0 <;> simp [TPerm.id, TPerm.eval_id xr] <;> rfl

theorem TPerm.eval_comp : ∀ {n : Nat} (g f : TPerm n) (x : Bits n),
    (TPerm.comp g f).eval x = g.eval (f.eval x)
  | 0, .nil, .nil, () => rfl
  | _ + 1, .cons bg g0 g1, .cons bf f0 f1, (x0, xr) => by
      cases x0 <;> cases bf <;> simp [TPerm.comp, TPerm.eval_comp] <;> rfl

theorem TPerm.comp_id_left : ∀ {n : Nat} (f : TPerm n), TPerm.comp (TPerm.id n) f = f
  | 0, .nil => rfl
  | _ + 1, .cons bf f0 f1 => by
      cases bf <;> simp [TPerm.id, TPerm.comp, TPerm.comp_id_left]

theorem TPerm.comp_id_right : ∀ {n : Nat} (f : TPerm n), TPerm.comp f (TPerm.id n) = f
  | 0, .nil => rfl
  | _ + 1, .cons bf f0 f1 => by
      simp [TPerm.id, TPerm.comp, TPerm.comp_id_right]

theorem TPerm.comp_assoc : ∀ {n : Nat} (h g f : TPerm n),
    TPerm.comp (TPerm.comp h g) f = TPerm.comp h (TPerm.comp g f)
  | 0, .nil, .nil, .nil => rfl
  | _ + 1, .cons bh h0 h1, .cons bg g0 g1, .cons bf f0 f1 => by
      cases bh <;> cases bg <;> cases bf <;> simp [TPerm.comp, TPerm.comp_assoc]

theorem TPerm.comp_left_inv : ∀ {n : Nat} (f : TPerm n), TPerm.comp f.inv f = TPerm.id n
  | 0, .nil => rfl
  | _ + 1, .cons bf f0 f1 => by
      cases bf <;> simp [TPerm.inv, TPerm.comp, TPerm.id, TPerm.comp_left_inv]

theorem TPerm.comp_right_inv : ∀ {n : Nat} (f : TPerm n), TPerm.comp f f.inv = TPerm.id n
  | 0, .nil => rfl
  | _ + 1, .cons bf f0 f1 => by
      cases bf <;> simp [TPerm.inv, TPerm.comp, TPerm.id, TPerm.comp_right_inv]

instance instGrpTPerm (n : Nat) : CliffordHierarchy.Grp (TPerm n) where
  one := TPerm.id n
  mul := TPerm.comp
  inv := TPerm.inv
  mul_assoc := TPerm.comp_assoc
  one_mul := TPerm.comp_id_left
  mul_one := TPerm.comp_id_right
  mul_left_inv := TPerm.comp_left_inv
  mul_right_inv := TPerm.comp_right_inv

theorem TPerm.inv_id (n : Nat) : (TPerm.id n).inv = TPerm.id n :=
  CliffordHierarchy.inv_one (G := TPerm n)

theorem TPerm.inv_comp {n : Nat} (a b : TPerm n) :
    (TPerm.comp a b).inv = TPerm.comp b.inv a.inv :=
  CliffordHierarchy.inv_mul (G := TPerm n) a b

/-!
  SECTION 2: CONSTRUCTIVE 2^n-STEP T_n-INVARIANT FILTRATION ON (Bits n → Bool)
-/

def fXor {α : Type} (f g : α → Bool) : α → Bool := fun x => xor (f x) (g x)
def fZero {α : Type} : α → Bool := fun _ => false

/-- Right action of T_n on Boolean functions: `(fAct h f) x = f (h.eval x)`. -/
def fAct {n : Nat} (h : TPerm n) (f : Bits n → Bool) : Bits n → Bool :=
  fun x => f (h.eval x)

def InFilt : (n : Nat) → Nat → (Bits n → Bool) → Prop
  | 0, 0, f => f () = false
  | 0, _ + 1, _ => True
  | n + 1, j, f =>
      let f0 : Bits n → Bool := fun xr => f (false, xr)
      let f1 : Bits n → Bool := fun xr => f (true, xr)
      if j % 2 = 0 then
        InFilt n (j / 2) f0 ∧ InFilt n (j / 2) f1
      else
        InFilt n (j / 2 + 1) f0 ∧ InFilt n (j / 2 + 1) f1 ∧ InFilt n (j / 2) (fXor f0 f1)

theorem inFilt_zero_iff : ∀ {n : Nat} {f : Bits n → Bool},
    InFilt n 0 f ↔ ∀ x, f x = false
  | 0, f => by
      constructor
      · intro h x; cases x; exact h
      · intro h; exact h ()
  | n + 1, f => by
      simp only [InFilt, Nat.zero_mod, ↓reduceIte, Nat.zero_div]
      rw [inFilt_zero_iff, inFilt_zero_iff]
      constructor
      · intro ⟨h0, h1⟩ ⟨x0, xr⟩
        cases x0
        · exact h0 xr
        · exact h1 xr
      · intro h
        exact ⟨fun xr => h (false, xr), fun xr => h (true, xr)⟩

theorem inFilt_top : ∀ (n : Nat) (f : Bits n → Bool), InFilt n (2 ^ n) f
  | 0, _ => trivial
  | n + 1, f => by
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by omega
      have hmod : (2 ^ (n + 1)) % 2 = 0 := by omega
      have hdiv : (2 ^ (n + 1)) / 2 = 2 ^ n := by omega
      simp only [InFilt, hmod, ↓reduceIte, hdiv]
      exact ⟨inFilt_top n _, inFilt_top n _⟩

theorem inFilt_xor : ∀ {n j : Nat} {f g : Bits n → Bool},
    InFilt n j f → InFilt n j g → InFilt n j (fXor f g)
  | 0, 0, f, g, hf, hg => by
      simp only [InFilt, fXor] at hf hg ⊢
      rw [hf, hg]; rfl
  | 0, _ + 1, _, _, _, _ => trivial
  | n + 1, j, f, g, hf, hg => by
      simp only [InFilt] at hf hg ⊢
      by_cases hev : j % 2 = 0
      · simp only [hev, ↓reduceIte] at hf hg ⊢
        exact ⟨inFilt_xor hf.1 hg.1, inFilt_xor hf.2 hg.2⟩
      · simp only [hev, ↓reduceIte] at hf hg ⊢
        refine ⟨inFilt_xor hf.1 hg.1, inFilt_xor hf.2.1 hg.2.1, ?_⟩
        have hEq : fXor (fun xr : Bits n => fXor f g (false, xr)) (fun xr : Bits n => fXor f g (true, xr)) =
                   fXor (fXor (fun xr : Bits n => f (false, xr)) (fun xr : Bits n => f (true, xr)))
                        (fXor (fun xr : Bits n => g (false, xr)) (fun xr : Bits n => g (true, xr))) := by
          funext xr
          simp only [fXor]
          cases f (false, xr) <;> cases f (true, xr) <;> cases g (false, xr) <;> cases g (true, xr) <;> rfl
        rw [hEq]
        exact inFilt_xor hf.2.2 hg.2.2

theorem inFilt_mono_succ : ∀ {n j : Nat} {f : Bits n → Bool},
    InFilt n j f → InFilt n (j + 1) f
  | 0, 0, _, _ => trivial
  | 0, _ + 1, _, _ => trivial
  | n + 1, j, f, hf => by
      simp only [InFilt] at hf ⊢
      by_cases h : j % 2 = 0
      · have h1 : (j + 1) % 2 ≠ 0 := by omega
        have hd : (j + 1) / 2 = j / 2 := by omega
        simp only [h, ↓reduceIte] at hf
        simp only [h1, ↓reduceIte, hd]
        exact ⟨inFilt_mono_succ hf.1, inFilt_mono_succ hf.2, inFilt_xor hf.1 hf.2⟩
      · have h1 : (j + 1) % 2 = 0 := by omega
        have hd : (j + 1) / 2 = j / 2 + 1 := by omega
        simp only [h, ↓reduceIte] at hf
        simp only [h1, ↓reduceIte, hd]
        exact ⟨hf.1, hf.2.1⟩

theorem inFilt_zero_all (n : Nat) : ∀ j : Nat, InFilt n j (fZero : Bits n → Bool)
  | 0 => inFilt_zero_iff.mpr (fun _ => rfl)
  | j + 1 => inFilt_mono_succ (inFilt_zero_all n j)

/-- CORE FILTRATION THEOREM:
    1. Every `W_j` is `T_n`-invariant (`InFilt n j f → InFilt n j (fAct h f)`).
    2. Every `h ∈ T_n` acts trivially on `W_{j+1} / W_j`:
       `InFilt n (j + 1) f → InFilt n j (fXor (fAct h f) f)`. -/
theorem inFilt_act_and_diff : ∀ (n : Nat),
    (∀ j (h : TPerm n) (f : Bits n → Bool), InFilt n j f → InFilt n j (fAct h f)) ∧
    (∀ j (h : TPerm n) (f : Bits n → Bool), InFilt n (j + 1) f → InFilt n j (fXor (fAct h f) f))
  | 0 => by
      constructor
      · intro j h f hf
        cases h; cases j
        · exact hf
        · trivial
      · intro j h f _
        cases h; cases j
        · change xor (f ()) (f ()) = false; cases f () <;> rfl
        · trivial
  | n + 1 => by
      have ⟨ihAct, ihDiff⟩ := inFilt_act_and_diff n
      have hDiff : ∀ j (h : TPerm (n + 1)) (f : Bits (n + 1) → Bool),
          InFilt (n + 1) (j + 1) f → InFilt (n + 1) j (fXor (fAct h f) f) := by
        intro j h f hf
        cases h with
        | cons b h0 h1 =>
          let f0 : Bits n → Bool := fun xr => f (false, xr)
          let f1 : Bits n → Bool := fun xr => f (true, xr)
          let g0 : Bits n → Bool := if b then f1 else f0
          let g1 : Bits n → Bool := if b then f0 else f1
          have h0eq : (fun xr : Bits n => fXor (fAct (.cons b h0 h1) f) f (false, xr)) =
                      fXor (fXor (fAct h0 g0) g0) (fXor g0 f0) := by
            funext xr
            cases b <;>
              simp only [fXor, fAct, TPerm.eval_cons, g0, f0, f1, Bool.false_xor, Bool.false_eq_true, ↓reduceIte] <;>
              cases f (false, xr) <;> cases f (true, xr) <;>
              cases f (false, h0.eval xr) <;> cases f (true, h0.eval xr) <;> rfl
          have h1eq : (fun xr : Bits n => fXor (fAct (.cons b h0 h1) f) f (true, xr)) =
                      fXor (fXor (fAct h1 g1) g1) (fXor g1 f1) := by
            funext xr
            cases b <;>
              simp only [fXor, fAct, TPerm.eval_cons, g1, f0, f1, Bool.true_xor, Bool.not_false, Bool.not_true,
                         Bool.false_eq_true, ↓reduceIte] <;>
              cases f (false, xr) <;> cases f (true, xr) <;>
              cases f (false, h1.eval xr) <;> cases f (true, h1.eval xr) <;> rfl
          simp only [InFilt] at hf ⊢
          by_cases hev : j % 2 = 0
          · have h1odd : (j + 1) % 2 ≠ 0 := by omega
            have hd : (j + 1) / 2 = j / 2 := by omega
            simp only [h1odd, ↓reduceIte, hd] at hf
            simp only [hev, ↓reduceIte]
            have hg0 : InFilt n (j / 2 + 1) g0 := by cases b; exact hf.1; exact hf.2.1
            have hg1 : InFilt n (j / 2 + 1) g1 := by cases b; exact hf.2.1; exact hf.1
            have hgf0 : InFilt n (j / 2) (fXor g0 f0) := by
              cases b
              · have : fXor f0 f0 = fZero := by funext x; simp [fXor, fZero]
                simp only [g0, Bool.false_eq_true, ↓reduceIte, this]
                exact inFilt_zero_all n (j / 2)
              · simp only [g0, ↓reduceIte]
                have hcomm : fXor f1 f0 = fXor f0 f1 := by funext x; simp [fXor, Bool.xor_comm]
                rw [hcomm]; exact hf.2.2
            have hgf1 : InFilt n (j / 2) (fXor g1 f1) := by
              cases b
              · have : fXor f1 f1 = fZero := by funext x; simp [fXor, fZero]
                simp only [g1, Bool.false_eq_true, ↓reduceIte, this]
                exact inFilt_zero_all n (j / 2)
              · simp only [g1, ↓reduceIte]
                exact hf.2.2
            rw [h0eq, h1eq]
            exact ⟨inFilt_xor (ihDiff (j / 2) h0 g0 hg0) hgf0,
                   inFilt_xor (ihDiff (j / 2) h1 g1 hg1) hgf1⟩
          · have h1ev : (j + 1) % 2 = 0 := by omega
            have hd : (j + 1) / 2 = j / 2 + 1 := by omega
            simp only [h1ev, ↓reduceIte, hd] at hf
            simp only [hev, ↓reduceIte]
            have hg0 : InFilt n (j / 2 + 1) g0 := by cases b; exact hf.1; exact hf.2
            have hg1 : InFilt n (j / 2 + 1) g1 := by cases b; exact hf.2; exact hf.1
            have hsum_eq : fXor (fun xr : Bits n => fXor (fAct (.cons b h0 h1) f) f (false, xr))
                                (fun xr : Bits n => fXor (fAct (.cons b h0 h1) f) f (true, xr)) =
                           fXor (fXor (fAct h0 g0) g0) (fXor (fAct h1 g1) g1) := by
              funext xr
              cases b <;>
                simp only [fXor, fAct, TPerm.eval_cons, g0, g1, f0, f1, Bool.false_xor, Bool.true_xor,
                           Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
                cases f (false, xr) <;> cases f (true, xr) <;>
                cases f (false, h0.eval xr) <;> cases f (true, h0.eval xr) <;>
                cases f (false, h1.eval xr) <;> cases f (true, h1.eval xr) <;> rfl
            have h0eq' : (fun xr : Bits n => fXor (fAct (.cons b h0 h1) f) f (false, xr)) =
                         fXor (fAct h0 g0) f0 := by
              funext xr; cases b <;> simp [fXor, fAct, g0, f0, f1]
            have h1eq' : (fun xr : Bits n => fXor (fAct (.cons b h0 h1) f) f (true, xr)) =
                         fXor (fAct h1 g1) f1 := by
              funext xr; cases b <;> simp [fXor, fAct, g1, f0, f1]
            rw [hsum_eq, h0eq', h1eq']
            exact ⟨inFilt_xor (ihAct (j / 2 + 1) h0 g0 hg0) hf.1,
                   inFilt_xor (ihAct (j / 2 + 1) h1 g1 hg1) hf.2,
                   inFilt_xor (ihDiff (j / 2) h0 g0 hg0) (ihDiff (j / 2) h1 g1 hg1)⟩
      constructor
      · intro j h f hf
        cases j with
        | zero =>
            rw [inFilt_zero_iff] at hf ⊢
            intro x; exact hf (h.eval x)
        | succ j' =>
            have hd := hDiff j' h f hf
            have hd' := inFilt_mono_succ hd
            have hrec : fAct h f = fXor (fXor (fAct h f) f) f := by
              funext x; simp only [fXor]; cases fAct h f x <;> cases f x <;> rfl
            rw [hrec]
            exact inFilt_xor hd' hf
      · exact hDiff

theorem inFilt_act {n j : Nat} (h : TPerm n) {f : Bits n → Bool}
    (hf : InFilt n j f) : InFilt n j (fAct h f) :=
  (inFilt_act_and_diff n).1 j h f hf

theorem inFilt_diff {n j : Nat} (h : TPerm n) {f : Bits n → Bool}
    (hf : InFilt n (j + 1) f) : InFilt n j (fXor (fAct h f) f) :=
  (inFilt_act_and_diff n).2 j h f hf

/-!
  SECTION 3: SIGNED UNITRIANGULAR GROUP G_n = C_4 × (F_2^{2^n} ⋊ T_n) ⊇ P_n
-/

theorem fin4_add_assoc : ∀ a b c : Fin 4, a + b + c = a + (b + c) := by decide
theorem fin4_neg_add : ∀ a : Fin 4, -a + a = 0 := by decide
theorem fin4_add_neg : ∀ a : Fin 4, a + -a = 0 := by decide
theorem fin4_comm_zero : ∀ a b : Fin 4, a + b + -a + -b = 0 := by decide

structure SignedUnitri (n : Nat) where
  phase : Fin 4
  sign : Bits n → Bool
  perm : TPerm n

def SignedUnitri.one (n : Nat) : SignedUnitri n :=
  ⟨0, fZero, TPerm.id n⟩

def SignedUnitri.mul {n : Nat} (a b : SignedUnitri n) : SignedUnitri n :=
  ⟨a.phase + b.phase, fXor a.sign (fAct a.perm.inv b.sign), TPerm.comp a.perm b.perm⟩

def SignedUnitri.inv {n : Nat} (a : SignedUnitri n) : SignedUnitri n :=
  ⟨-a.phase, fAct a.perm a.sign, a.perm.inv⟩

theorem fAct_id {n : Nat} (f : Bits n → Bool) : fAct (TPerm.id n) f = f := by
  funext x; simp [fAct, TPerm.eval_id]

theorem fAct_comp {n : Nat} (g h : TPerm n) (f : Bits n → Bool) :
    fAct (TPerm.comp g h) f = fAct h (fAct g f) := by
  funext x; simp [fAct, TPerm.eval_comp]

theorem fAct_xor {n : Nat} (h : TPerm n) (f g : Bits n → Bool) :
    fAct h (fXor f g) = fXor (fAct h f) (fAct h g) := by
  funext x; simp [fAct, fXor]

theorem fXor_assoc {α : Type} (a b c : α → Bool) : fXor (fXor a b) c = fXor a (fXor b c) := by
  funext x; simp only [fXor]; cases a x <;> cases b x <;> cases c x <;> rfl

theorem fXor_zero_left {α : Type} (a : α → Bool) : fXor fZero a = a := by
  funext x; simp [fXor, fZero]

theorem fXor_zero_right {α : Type} (a : α → Bool) : fXor a fZero = a := by
  funext x; simp [fXor, fZero]

theorem fXor_self {α : Type} (a : α → Bool) : fXor a a = fZero := by
  funext x; simp [fXor, fZero]

theorem fXor_comm {α : Type} (a b : α → Bool) : fXor a b = fXor b a := by
  funext x; simp [fXor, Bool.xor_comm]

theorem SignedUnitri.ext {n : Nat} {a b : SignedUnitri n}
    (hp : a.phase = b.phase) (hs : a.sign = b.sign) (hπ : a.perm = b.perm) : a = b := by
  cases a; cases b; simp only [mk.injEq]; exact ⟨hp, hs, hπ⟩

instance instGrpSignedUnitri (n : Nat) : CliffordHierarchy.Grp (SignedUnitri n) where
  one := SignedUnitri.one n
  mul := SignedUnitri.mul
  inv := SignedUnitri.inv
  mul_assoc a b c := by
    apply SignedUnitri.ext
    · exact fin4_add_assoc a.phase b.phase c.phase
    · simp only [SignedUnitri.mul, TPerm.inv_comp, fAct_comp, fAct_xor, fXor_assoc]
    · exact TPerm.comp_assoc a.perm b.perm c.perm
  one_mul a := by
    apply SignedUnitri.ext
    · simp [SignedUnitri.one, SignedUnitri.mul]
    · simp [SignedUnitri.one, SignedUnitri.mul, TPerm.inv_id, fAct_id, fXor_zero_left]
    · exact TPerm.comp_id_left a.perm
  mul_one a := by
    apply SignedUnitri.ext
    · simp [SignedUnitri.one, SignedUnitri.mul]
    · simp only [SignedUnitri.one, SignedUnitri.mul]
      have hz : fAct a.perm.inv (fZero : Bits n → Bool) = fZero := by funext x; rfl
      rw [hz, fXor_zero_right]
    · exact TPerm.comp_id_right a.perm
  mul_left_inv a := by
    apply SignedUnitri.ext
    · exact fin4_neg_add a.phase
    · simp only [SignedUnitri.one, SignedUnitri.mul, SignedUnitri.inv]
      have hinv : a.perm.inv.inv = a.perm := CliffordHierarchy.inv_inv (G := TPerm n) a.perm
      rw [hinv, fXor_self]
    · exact TPerm.comp_left_inv a.perm
  mul_right_inv a := by
    apply SignedUnitri.ext
    · exact fin4_add_neg a.phase
    · simp only [SignedUnitri.one, SignedUnitri.mul, SignedUnitri.inv, ← fAct_comp,
                 TPerm.comp_right_inv, fAct_id, fXor_self]
    · exact TPerm.comp_right_inv a.perm

/-- Lifting an ascending central series `ZT` of `TPerm n` to `SignedUnitri n`. -/
def ZSigned {n : Nat} (ZT : Nat → TPerm n → Prop) (j : Nat) (g : SignedUnitri n) : Prop :=
  if j = 0 then
    g = SignedUnitri.one n
  else if j ≤ 2 ^ n + 1 then
    g.perm = TPerm.id n ∧ InFilt n (j - 1) g.sign
  else
    ZT (j - (2 ^ n + 1)) g.perm

/-- Commutator in `SignedUnitri n` when `h.perm = id`. -/
theorem signed_comm_perm_id {n : Nat} (g h : SignedUnitri n) (hpid : h.perm = TPerm.id n) :
    CliffordHierarchy.comm h g =
      ⟨0, fXor (fAct g.perm.inv h.sign) h.sign, TPerm.id n⟩ := by
  apply SignedUnitri.ext
  · exact fin4_comm_zero h.phase g.phase
  · simp only [CliffordHierarchy.comm, CliffordHierarchy.Grp.mul, CliffordHierarchy.Grp.inv,
               SignedUnitri.mul, SignedUnitri.inv, hpid, TPerm.inv_id, TPerm.comp_id_left,
               TPerm.comp_id_right, fAct_id, ← fAct_comp]
    funext x
    simp only [fXor, fAct, TPerm.eval_comp]
    have hx : g.perm.eval (g.perm.inv.eval x) = x := by
      rw [← TPerm.eval_comp, TPerm.comp_right_inv, TPerm.eval_id]
    rw [hx]
    cases h.sign x <;> cases g.sign x <;> cases h.sign (g.perm.inv.eval x) <;> rfl
  · simp only [CliffordHierarchy.comm, CliffordHierarchy.Grp.mul, CliffordHierarchy.Grp.inv,
               SignedUnitri.mul, SignedUnitri.inv, hpid, TPerm.inv_id, TPerm.comp_id_left,
               TPerm.comp_id_right, TPerm.comp_right_inv]

theorem signed_ascending_central_series {n : Nat} {ZT : Nat → TPerm n → Prop}
    (hZT : CliffordHierarchy.AscendingCentralSeries (fun _ : TPerm n => True) ZT) :
    CliffordHierarchy.AscendingCentralSeries (fun _ : SignedUnitri n => True) (ZSigned ZT) where
  z0_trivial g hg := by
    simp only [ZSigned, ↓reduceIte] at hg
    exact hg
  comm_desc j g h _ hh := by
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hnz : j + 1 ≠ 0 := Nat.add_one_ne_zero j
    simp only [ZSigned, hnz, ↓reduceIte] at hh
    simp only [ZSigned]
    by_cases hj0 : j = 0
    · subst hj0
      have hle : 1 ≤ 2 ^ n + 1 := by omega
      simp only [hle, ↓reduceIte, Nat.sub_self] at hh
      simp only [↓reduceIte]
      rw [signed_comm_perm_id g h hh.1]
      apply SignedUnitri.ext
      · rfl
      · funext x
        have hs0 := inFilt_zero_iff.mp hh.2
        simp [fXor, fAct, SignedUnitri.one, fZero, hs0]
      · rfl
    · by_cases hj1 : j + 1 ≤ 2 ^ n + 1
      · have hjle : j ≤ 2 ^ n + 1 := by omega
        simp only [hj1, ↓reduceIte] at hh
        simp only [hj0, ↓reduceIte, hjle]
        rw [signed_comm_perm_id g h hh.1]
        refine ⟨rfl, ?_⟩
        have hsub : j + 1 - 1 = (j - 1) + 1 := by omega
        rw [hsub] at hh
        exact inFilt_diff g.perm.inv hh.2
      · simp only [hj1, ↓reduceIte] at hh
        have hperm_comm : (CliffordHierarchy.comm h g).perm = CliffordHierarchy.comm h.perm g.perm := rfl
        have hk : (j + 1) - (2 ^ n + 1) = (j - (2 ^ n + 1)) + 1 := by omega
        rw [hk] at hh
        have hdesc : ZT (j - (2 ^ n + 1)) (CliffordHierarchy.comm h.perm g.perm) :=
          hZT.comm_desc (j - (2 ^ n + 1)) g.perm h.perm trivial hh
        by_cases hj2 : j ≤ 2 ^ n + 1
        · have hsub0 : j - (2 ^ n + 1) = 0 := by omega
          rw [hsub0] at hdesc
          have hcid : CliffordHierarchy.comm h.perm g.perm = TPerm.id n := hZT.z0_trivial _ hdesc
          simp only [hj0, ↓reduceIte, hj2]
          refine ⟨by rw [hperm_comm, hcid], ?_⟩
          have hsub1 : j - 1 = 2 ^ n := by omega
          rw [hsub1]
          exact inFilt_top n _
        · simp only [hj0, ↓reduceIte, hj2]
          rw [hperm_comm]
          exact hdesc

theorem signed_in_top {n c : Nat} {ZT : Nat → TPerm n → Prop}
    (hZT : CliffordHierarchy.AscendingCentralSeries (fun _ : TPerm n => True) ZT)
    (hc : ∀ π : TPerm n, ZT c π) (g : SignedUnitri n) :
    ZSigned ZT (2 ^ n + 1 + c) g := by
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  simp only [ZSigned]
  by_cases hc0 : c = 0
  · subst hc0
    have hnz : 2 ^ n + 1 + 0 ≠ 0 := by omega
    have hle : 2 ^ n + 1 + 0 ≤ 2 ^ n + 1 := by omega
    have hsub : 2 ^ n + 1 + 0 - 1 = 2 ^ n := by omega
    simp only [hnz, ↓reduceIte, hle, hsub]
    exact ⟨hZT.z0_trivial g.perm (hc g.perm), inFilt_top n g.sign⟩
  · have hnz : 2 ^ n + 1 + c ≠ 0 := by omega
    have hgt : ¬ (2 ^ n + 1 + c ≤ 2 ^ n + 1) := by omega
    have hsub : 2 ^ n + 1 + c - (2 ^ n + 1) = c := by omega
    simp only [hnz, ↓reduceIte, hgt, hsub]
    exact hc g.perm

/-!
  SECTION 4: COMPLETE NILPOTENCY OF TPerm n FOR ALL n ∈ ℕ
-/

def splitLast : {n : Nat} → TPerm (n + 1) → (Bits n → Bool) × TPerm n
  | 0, .cons b .nil .nil => (fun () => b, .nil)
  | _ + 1, .cons b h0 h1 =>
      let (f0, q0) := splitLast h0
      let (f1, q1) := splitLast h1
      (fun (x0, xr) => if x0 then f1 xr else f0 xr, .cons b q0 q1)

theorem splitLast_id : ∀ (n : Nat), splitLast (TPerm.id (n + 1)) = (fZero, TPerm.id n)
  | 0 => rfl
  | n + 1 => by
      change (fun (x : Bool × Bits n) =>
        if x.1 then (splitLast (TPerm.id (n + 1))).1 x.2 else (splitLast (TPerm.id (n + 1))).1 x.2,
        TPerm.cons false (splitLast (TPerm.id (n + 1))).2 (splitLast (TPerm.id (n + 1))).2) = _
      rw [splitLast_id n]
      refine Prod.ext ?_ rfl
      funext ⟨x0, xr⟩
      cases x0 <;> rfl

theorem splitLast_injective : ∀ {n : Nat} {a b : TPerm (n + 1)},
    splitLast a = splitLast b → a = b
  | 0, .cons ba .nil .nil, .cons bb .nil .nil, h => by
      simp only [splitLast, Prod.mk.injEq] at h
      have hb : ba = bb := congrFun h.1 ()
      rw [hb]
  | n + 1, .cons ba a0 a1, .cons bb b0 b1, h => by
      simp only [splitLast, Prod.mk.injEq, TPerm.cons.injEq] at h
      obtain ⟨hf, hbab, hq0, hq1⟩ := h
      have hf0 : (splitLast a0).1 = (splitLast b0).1 := by
        funext xr
        have hx := congrFun hf (false, xr)
        simpa using hx
      have hf1 : (splitLast a1).1 = (splitLast b1).1 := by
        funext xr
        have hx := congrFun hf (true, xr)
        simpa using hx
      have ha0 : a0 = b0 := splitLast_injective (Prod.ext hf0 hq0)
      have ha1 : a1 = b1 := splitLast_injective (Prod.ext hf1 hq1)
      rw [hbab, ha0, ha1]

theorem splitLast_comp : ∀ {n : Nat} (g f : TPerm (n + 1)),
    splitLast (TPerm.comp g f) =
      (fXor (fAct (splitLast f).2 (splitLast g).1) (splitLast f).1,
       TPerm.comp (splitLast g).2 (splitLast f).2)
  | 0, .cons bg .nil .nil, .cons bf .nil .nil => by
      cases bf <;> simp only [TPerm.comp, Bool.false_eq_true, ↓reduceIte, splitLast]
      · refine Prod.ext ?_ rfl; funext (); simp [fXor, fAct]
      · refine Prod.ext ?_ rfl; funext (); simp [fXor, fAct, Bool.xor_comm]
  | n + 1, .cons bg g0 g1, .cons bf f0 f1 => by
      cases bf
      · simp only [TPerm.comp, Bool.false_eq_true, ↓reduceIte, splitLast]
        rw [splitLast_comp g0 f0, splitLast_comp g1 f1]
        refine Prod.ext ?_ rfl
        funext ⟨x0, xr⟩
        cases x0 <;> simp [fXor, fAct]
      · simp only [TPerm.comp, ↓reduceIte, splitLast]
        rw [splitLast_comp g1 f0, splitLast_comp g0 f1]
        refine Prod.ext ?_ rfl
        funext ⟨x0, xr⟩
        cases x0 <;> simp [fXor, fAct]

theorem splitLast_comm_top_id_exact {n : Nat} (g h : TPerm (n + 1))
    (hTop : (splitLast h).2 = TPerm.id n) :
    splitLast (CliffordHierarchy.comm h g) =
      (fXor (fAct (splitLast g).2.inv (splitLast h).1) (splitLast h).1, TPerm.id n) := by
  have hInv : ∀ a : TPerm (n + 1),
      (splitLast a.inv).2 = (splitLast a).2.inv ∧
      (splitLast a.inv).1 = fAct (splitLast a).2.inv (splitLast a).1 := by
    intro a
    have h1 := splitLast_comp a a.inv
    rw [TPerm.comp_right_inv, splitLast_id] at h1
    simp only [Prod.mk.injEq] at h1
    have hq : (splitLast a.inv).2 = (splitLast a).2.inv := by
      have hmul := congrArg (TPerm.comp (splitLast a).2.inv) h1.2
      rw [← TPerm.comp_assoc, TPerm.comp_left_inv, TPerm.comp_id_left, TPerm.comp_id_right] at hmul
      exact hmul.symm
    refine ⟨hq, ?_⟩
    rw [hq] at h1
    funext x
    have hx := congrFun h1.1 x
    simp only [fXor, fZero] at hx
    cases hA : fAct (splitLast a).2.inv (splitLast a).1 x <;>
      cases hB : (splitLast a.inv).1 x <;>
      simp [hA, hB] at hx ⊢
  obtain ⟨hInvQ_h, hInvF_h⟩ := hInv h
  obtain ⟨hInvQ_g, hInvF_g⟩ := hInv g
  rw [hTop, TPerm.inv_id] at hInvQ_h
  rw [hTop, TPerm.inv_id, fAct_id] at hInvF_h
  change splitLast (TPerm.comp (TPerm.comp (TPerm.comp h g) h.inv) g.inv) = _
  rw [splitLast_comp, splitLast_comp, splitLast_comp, hTop, hInvQ_h, hInvQ_g, hInvF_h, hInvF_g]
  simp only [TPerm.comp_id_left, TPerm.comp_id_right, TPerm.comp_right_inv]
  refine Prod.ext ?_ rfl
  funext x
  simp only [fXor, fAct, TPerm.eval_id]
  have hxg : (splitLast g).2.eval ((splitLast g).2.inv.eval x) = x := by
    rw [← TPerm.eval_comp, TPerm.comp_right_inv, TPerm.eval_id]
  rw [hxg]
  cases (splitLast h).1 x <;> cases (splitLast g).1 ((splitLast g).2.inv.eval x) <;>
    cases (splitLast h).1 ((splitLast g).2.inv.eval x) <;> rfl

/-- Explicit ascending central series of `TPerm n` (length `2^n - 1`). -/
def ZTPerm : (n : Nat) → Nat → TPerm n → Prop
  | 0, _, _ => True
  | n + 1, j, π =>
      if j = 0 then
        π = TPerm.id (n + 1)
      else if j ≤ 2 ^ n then
        (splitLast π).2 = TPerm.id n ∧ InFilt n j (splitLast π).1
      else
        ZTPerm n (j - 2 ^ n) (splitLast π).2

theorem ztperm_series : ∀ (n : Nat),
    CliffordHierarchy.AscendingCentralSeries (fun _ : TPerm n => True) (ZTPerm n) ∧
    (∀ π : TPerm n, ZTPerm n (2 ^ n - 1) π)
  | 0 => by
      refine ⟨⟨?_, ?_⟩, fun _ => trivial⟩
      · intro g _; cases g; rfl
      · intro _ _ _ _ _; trivial
  | n + 1 => by
      obtain ⟨ihSer, ihTop⟩ := ztperm_series n
      have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      constructor
      · refine ⟨?_, ?_⟩
        · intro g hg
          simp only [ZTPerm, ↓reduceIte] at hg
          exact hg
        · intro j g h _ hh
          have hnz : j + 1 ≠ 0 := Nat.add_one_ne_zero j
          simp only [ZTPerm, hnz, ↓reduceIte] at hh
          simp only [ZTPerm]
          by_cases hj0 : j = 0
          · subst hj0
            simp only [hpow, ↓reduceIte] at hh
            simp only [↓reduceIte]
            apply splitLast_injective
            rw [splitLast_comm_top_id_exact g h hh.1, splitLast_id]
            refine Prod.ext ?_ rfl
            have hd0 : InFilt n 0 (fXor (fAct (splitLast g).2.inv (splitLast h).1) (splitLast h).1) :=
              inFilt_diff (splitLast g).2.inv hh.2
            funext x
            exact inFilt_zero_iff.mp hd0 x
          · by_cases hj1 : j + 1 ≤ 2 ^ n
            · have hjle : j ≤ 2 ^ n := by omega
              simp only [hj1, ↓reduceIte] at hh
              simp only [hj0, ↓reduceIte, hjle]
              rw [splitLast_comm_top_id_exact g h hh.1]
              exact ⟨rfl, inFilt_diff (splitLast g).2.inv hh.2⟩
            · simp only [hj1, ↓reduceIte] at hh
              have hTopComm : (splitLast (CliffordHierarchy.comm h g)).2 =
                              CliffordHierarchy.comm (splitLast h).2 (splitLast g).2 := by
                have hInvQ : ∀ a : TPerm (n + 1), (splitLast a.inv).2 = (splitLast a).2.inv := by
                  intro a
                  have h1 := splitLast_comp a a.inv
                  rw [TPerm.comp_right_inv, splitLast_id] at h1
                  have hmul := congrArg (TPerm.comp (splitLast a).2.inv) (congrArg Prod.snd h1)
                  rw [← TPerm.comp_assoc, TPerm.comp_left_inv, TPerm.comp_id_left, TPerm.comp_id_right] at hmul
                  exact hmul.symm
                change (splitLast (TPerm.comp (TPerm.comp (TPerm.comp h g) h.inv) g.inv)).2 = _
                rw [splitLast_comp, splitLast_comp, splitLast_comp, hInvQ h, hInvQ g]
                rfl
              have hk : (j + 1) - 2 ^ n = (j - 2 ^ n) + 1 := by omega
              rw [hk] at hh
              have hdesc := ihSer.comm_desc (j - 2 ^ n) (splitLast g).2 (splitLast h).2 trivial hh
              by_cases hj2 : j ≤ 2 ^ n
              · have hjeq : j = 2 ^ n := by omega
                have hsub0 : j - 2 ^ n = 0 := by omega
                rw [hsub0] at hdesc
                have hcid : CliffordHierarchy.comm (splitLast h).2 (splitLast g).2 = TPerm.id n :=
                  ihSer.z0_trivial _ hdesc
                simp only [hj0, ↓reduceIte, hj2]
                refine ⟨by rw [hTopComm, hcid], ?_⟩
                rw [hjeq]
                exact inFilt_top n _
              · simp only [hj0, ↓reduceIte, hj2]
                rw [hTopComm]
                exact hdesc
      · intro π
        simp only [ZTPerm]
        have hnz : 2 ^ (n + 1) - 1 ≠ 0 := by omega
        by_cases hn0 : n = 0
        · subst hn0
          have h1 : 2 ^ 1 - 1 = 1 := rfl
          have h2 : 2 ^ 0 = 1 := rfl
          rw [h1, h2]
          simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.le_refl]
          exact ⟨by cases (splitLast π).2; rfl, inFilt_top 0 _⟩
        · have h2n : 2 ≤ 2 ^ n := by
            cases n with
            | zero => exact absurd rfl hn0
            | succ m =>
                have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
                omega
          have hgt : ¬ (2 ^ (n + 1) - 1 ≤ 2 ^ n) := by omega
          have hsub : (2 ^ (n + 1) - 1) - 2 ^ n = 2 ^ n - 1 := by omega
          simp only [hnz, ↓reduceIte, hgt, hsub]
          exact ihTop (splitLast π).2

/-- MAIN NILPOTENCY THEOREM FOR THE SIGNED STRICTLY LOWER-UNITRIANGULAR GROUP `G_n`:
    For EVERY `n : Nat` and EVERY Pauli subgroup `P ⊆ SignedUnitri n`,
    EVERY element `g ∈ SignedUnitri n` lies in `C_{2^{n+1} + 1}(n) ⊆ C_∞(n)`! -/
theorem signed_unitri_in_hierarchy (n : Nat)
    {P : SignedUnitri n → Prop} (hP : CliffordHierarchy.PauliSubgroup P)
    (g : SignedUnitri n) :
    CliffordHierarchy.InCH P (2 ^ (n + 1)) g := by
  obtain ⟨hZT, hTop⟩ := ztperm_series n
  have hSeries := signed_ascending_central_series hZT
  have hInTop := signed_in_top hZT hTop g
  have hLen : 2 ^ n + 1 + (2 ^ n - 1) = 2 ^ (n + 1) := by
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  rw [hLen] at hInTop
  exact CliffordHierarchy.ascending_central_series_in_ch hP (fun _ _ => trivial) hSeries (2 ^ (n + 1)) hInTop

/-- COROLLARY: Every strictly lower-unitriangular permutation `π ∈ T_n` AND its controlled gate
    `C(π) ∈ T_{n+1}` automatically lie in the Clifford hierarchy `C_∞`! -/
theorem controlled_unitri_in_hierarchy (n : Nat)
    {P : SignedUnitri (n + 1) → Prop} (hP : CliffordHierarchy.PauliSubgroup P)
    (π : TPerm n) :
    CliffordHierarchy.InCH P (2 ^ (n + 2)) ⟨0, fZero, π.ctrl⟩ :=
  signed_unitri_in_hierarchy (n + 1) hP ⟨0, fZero, π.ctrl⟩

end UnitriangularGroup
