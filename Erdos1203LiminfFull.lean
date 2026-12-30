/-
  Erdos1203LiminfFull.lean
  Standalone zero-Mathlib Lean 4 (v4.37.1) end-to-end formalization of the
  sharpened asymptotic lower bounds for Erdos Problem #1203:
    F(n) = max_{k >= 3} omega(n + k) * (log(log k) / log k)

  Closes the analytic-to-arithmetic bridge left separate in `Erdos1203Liminf.lean`
  by combining inside a single `LogExpModel` theorem:
    1. Minimal ordered-field + `(exp, ln)` interface `LogExpModel` (a structure
       parameter, NOT a Lean `axiom`), with zero-calculus proof that
       `w(x) = ln(ln x) / ln x` satisfies `w(a) <= w(k) ∨ w(b) <= w(k)` for all
       `1 < a <= k <= b`.
    2. Certified exact-rational `2 * atanh` power-series bounds checked in the
       Lean kernel (no `native_decide`), lifted directly into `LogExpModel`.
    3. Smooth-pair dichotomy `(m, m + 1)` with explicit Stormer (1897) finiteness
       hypothesis `hstormer`:
         - `P6_liminf_bound_full`: `P_6 = 30030`, for all `n > 30030 * M13` there
           exists `k ∈ [4, 60063]` with `7 <= omega (n + k)` and
           `61 / 40 = 1.525 < omega (n + k) * w(k)` (`+10.24%` over published `1.38401`).
         - `P4_bound_full`: `P_4 = 210`, for all `n > 210 * M7` (classically
           `M7 = 4374`, giving `n > 918,540`) there exists `k ∈ [6, 425]` with
           `5 <= omega (n + k)` and `743 / 500 = 1.486 < omega (n + k) * w(k)`.

  Zero imports, zero `set_option`, zero `sorry`, zero `native_decide`,
  strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`) or zero axioms.
  Does NOT modify `Erdos1203.lean`, `Erdos1203Analytic.lean`, or `Erdos1203Liminf.lean`.

  Author: Jarett Dunn (@staccoverflow)
  License: MIT
-/

namespace Erdos1203LiminfFull

/-! ## Section 1: Exact nonnegative rationals and `atanh` bounds -/

structure QNat where
  num : Nat
  den : Nat
  hden : 0 < den

def QNat.pow (x : QNat) : Nat → QNat
  | 0 => ⟨1, 1, Nat.one_pos⟩
  | n + 1 =>
    let r := QNat.pow x n
    ⟨x.num * r.num, x.den * r.den, Nat.mul_pos x.hden r.hden⟩

def QNat.add (a b : QNat) : QNat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def QNat.mulNat (c : Nat) (a : QNat) : QNat :=
  ⟨c * a.num, a.den, a.hden⟩

def QNat.sub (a b : QNat) : QNat :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def QNat.leB (a b : QNat) : Bool :=
  a.num * b.den ≤ b.num * a.den

def atanhSumQ (u : QNat) : Nat → QNat
  | 0 => u
  | n + 1 =>
    let prev := atanhSumQ u n
    let p := u.pow (2 * (n + 1) + 1)
    let term : QNat := ⟨p.num, p.den * (2 * (n + 1) + 1), Nat.mul_pos p.hden (Nat.succ_pos _)⟩
    prev.add term

def atanhLoQ (p q N : Nat) (hp : 0 < p) (_hq : 0 < q) : QNat :=
  let u : QNat := ⟨p - q, p + q, Nat.add_pos_left hp q⟩
  QNat.mulNat 2 (atanhSumQ u N)

def atanhRemQ (p q N : Nat) (hp : 0 < p) (hq : 0 < q) : QNat :=
  let num := 2 * (p - q) ^ (2 * N + 3)
  let den := (2 * N + 3) * (p + q) ^ (2 * N + 1) * (4 * p * q)
  have hden : 0 < den :=
    Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.add_pos_left hp q)))
      (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) hp) hq)
  ⟨num, den, hden⟩

def atanhHiQ (p q N : Nat) (hp : 0 < p) (hq : 0 < q) : QNat :=
  (atanhLoQ p q N hp hq).add (atanhRemQ p q N hp hq)

/-! ## Section 2: Minimal ordered-field + `(exp, ln)` interface -/

structure LogExpModel (α : Type) where
  zero : α
  one : α
  add : α → α → α
  mul : α → α → α
  neg : α → α
  inv : α → α
  lt : α → α → Prop
  le : α → α → Prop
  exp : α → α
  ln : α → α

  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_one : ∀ a, mul a one = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one

  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_of_lt_of_le : ∀ a b c, lt a b → le b c → lt a c
  lt_of_le_of_lt : ∀ a b c, le a b → lt b c → lt a c
  le_of_lt : ∀ a b, lt a b → le a b
  lt_or_eq_of_le : ∀ a b, le a b → lt a b ∨ a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_lt_add_left : ∀ a b c, lt b c → lt (add a b) (add a c)
  add_le_add_left : ∀ a b c, le b c → le (add a b) (add a c)
  mul_lt_mul_of_pos_left : ∀ a b c, lt zero a → lt b c → lt (mul a b) (mul a c)
  mul_le_mul_of_nonneg_left : ∀ a b c, le zero a → le b c → le (mul a b) (mul a c)

  exp_zero : exp zero = one
  exp_add : ∀ x y, exp (add x y) = mul (exp x) (exp y)
  exp_pos : ∀ x, lt zero (exp x)
  ln_exp : ∀ x, ln (exp x) = x
  exp_ln : ∀ x, lt zero x → exp (ln x) = x
  one_add_lt_exp : ∀ x, x ≠ zero → lt (add one x) (exp x)

  atanh_lower : ∀ (p q N : Nat) (hp : 0 < p) (hq : 0 < q), q < p →
    ∀ (f : Nat → α),
      (f 0 = zero) →
      (∀ n, f (n + 1) = add (f n) one) →
      let lo := atanhLoQ p q N hp hq
      le (mul (f lo.num) (inv (f lo.den)))
         (ln (mul (f p) (inv (f q))))
  atanh_upper : ∀ (p q N : Nat) (hp : 0 < p) (hq : 0 < q), q < p →
    ∀ (f : Nat → α),
      (f 0 = zero) →
      (∀ n, f (n + 1) = add (f n) one) →
      let hi := atanhHiQ p q N hp hq
      le (ln (mul (f p) (inv (f q))))
         (mul (f hi.num) (inv (f hi.den)))

section AnalyticCore

variable {α : Type} (M : LogExpModel α)

local infixl:65 " +ₘ " => M.add
local infixl:70 " *ₘ " => M.mul
local infix:50 " <ₘ " => M.lt
local infix:50 " ≤ₘ " => M.le
local notation "Zₘ" => M.zero
local notation "Iₘ" => M.one

def subM (a b : α) : α := M.add a (M.neg b)
def divM (a b : α) : α := M.mul a (M.inv b)
def ofNatM : Nat → α
  | 0 => M.zero
  | n + 1 => M.add (ofNatM n) M.one
def ofFracM (p q : Nat) : α := divM M (ofNatM M p) (ofNatM M q)
def ofQM (q : QNat) : α := ofFracM M q.num q.den
def wM (x : α) : α := divM M (M.ln (M.ln x)) (M.ln x)

private theorem zero_addM (a : α) : (Zₘ +ₘ a) = a := by
  rw [M.add_comm, M.add_zero]

private theorem neg_addM (a : α) : (M.neg a +ₘ a) = Zₘ := by
  rw [M.add_comm, M.add_neg]

private theorem inv_mulM {a : α} (ha : a ≠ Zₘ) : (M.inv a *ₘ a) = Iₘ := by
  rw [M.mul_comm, M.mul_inv a ha]

private theorem one_mulM (a : α) : (Iₘ *ₘ a) = a := by
  rw [M.mul_comm, M.mul_one]

private theorem add_mulM (a b c : α) : ((a +ₘ b) *ₘ c) = ((a *ₘ c) +ₘ (b *ₘ c)) := by
  rw [M.mul_comm, M.mul_add, M.mul_comm c a, M.mul_comm c b]

private theorem mul_zeroM (a : α) : (a *ₘ Zₘ) = Zₘ := by
  have h : (a *ₘ Zₘ) +ₘ (a *ₘ Zₘ) = (a *ₘ Zₘ) +ₘ Zₘ := by
    rw [← M.mul_add, M.add_zero, M.add_zero]
  have h2 := congrArg (fun x => M.add (M.neg (a *ₘ Zₘ)) x) h
  simpa [← M.add_assoc, neg_addM M, zero_addM M, M.add_zero] using h2

private theorem zero_mulM (a : α) : (Zₘ *ₘ a) = Zₘ := by
  rw [M.mul_comm, mul_zeroM M]

private theorem ne_zero_of_posM {a : α} (h : Zₘ <ₘ a) : a ≠ Zₘ := by
  intro heq; subst heq; exact M.lt_irrefl _ h

private theorem zero_lt_oneM : Zₘ <ₘ Iₘ := by
  rcases M.le_total Zₘ Iₘ with h | h
  · rcases M.lt_or_eq_of_le Zₘ Iₘ h with hlt | heq
    · exact hlt
    · exact False.elim (M.zero_ne_one heq)
  · rcases M.lt_or_eq_of_le Iₘ Zₘ h with hlt | heq
    · have hneg_pos : Zₘ <ₘ M.neg Iₘ := by
        have h2 : (Iₘ +ₘ M.neg Iₘ) <ₘ (Zₘ +ₘ M.neg Iₘ) := by
          rw [M.add_comm Iₘ, M.add_comm Zₘ]
          exact M.add_lt_add_left _ _ _ hlt
        rw [M.add_neg, zero_addM M] at h2
        exact h2
      have hsq : (M.neg Iₘ *ₘ Zₘ) <ₘ (M.neg Iₘ *ₘ M.neg Iₘ) :=
        M.mul_lt_mul_of_pos_left _ _ _ hneg_pos hneg_pos
      rw [mul_zeroM M] at hsq
      have hnsq : (M.neg Iₘ *ₘ M.neg Iₘ) = Iₘ := by
        have e1 : ((Iₘ +ₘ M.neg Iₘ) *ₘ M.neg Iₘ) = Zₘ := by
          rw [M.add_neg, zero_mulM M]
        rw [add_mulM M, one_mulM M] at e1
        have e2 := congrArg (fun x => M.add Iₘ x) e1
        rw [← M.add_assoc, M.add_neg, zero_addM M, M.add_zero] at e2
        exact e2
      rw [hnsq] at hsq
      exact False.elim (M.lt_irrefl _ (M.lt_trans _ _ _ hsq hlt))
    · exact False.elim (M.zero_ne_one heq.symm)

private theorem mul_posM {a b : α} (ha : Zₘ <ₘ a) (hb : Zₘ <ₘ b) : Zₘ <ₘ (a *ₘ b) := by
  have h := M.mul_lt_mul_of_pos_left a Zₘ b ha hb
  rwa [mul_zeroM M] at h

private theorem inv_posM {a : α} (ha : Zₘ <ₘ a) : Zₘ <ₘ M.inv a := by
  have hne : a ≠ Zₘ := ne_zero_of_posM M ha
  rcases M.le_total Zₘ (M.inv a) with h | h
  · rcases M.lt_or_eq_of_le _ _ h with hlt | heq
    · exact hlt
    · have := M.mul_inv a hne
      rw [← heq, mul_zeroM M] at this
      exact False.elim (M.zero_ne_one this)
  · have hm := M.mul_le_mul_of_nonneg_left a (M.inv a) Zₘ (M.le_of_lt _ _ ha) h
    rw [M.mul_inv a hne, mul_zeroM M] at hm
    exact False.elim (M.lt_irrefl _ (M.lt_of_lt_of_le _ _ _ (zero_lt_oneM M) hm))

private theorem div_posM {a b : α} (ha : Zₘ <ₘ a) (hb : Zₘ <ₘ b) : Zₘ <ₘ divM M a b :=
  mul_posM M ha (inv_posM M hb)

private theorem add_lt_add_rightM {a b c : α} (h : a <ₘ b) : (a +ₘ c) <ₘ (b +ₘ c) := by
  rw [M.add_comm a c, M.add_comm b c]
  exact M.add_lt_add_left c a b h

private theorem add_le_add_rightM {a b c : α} (h : a ≤ₘ b) : (a +ₘ c) ≤ₘ (b +ₘ c) := by
  rw [M.add_comm a c, M.add_comm b c]
  exact M.add_le_add_left c a b h

private theorem add_le_addM {a b c d : α} (h1 : a ≤ₘ b) (h2 : c ≤ₘ d) :
    (a +ₘ c) ≤ₘ (b +ₘ d) :=
  M.le_trans _ _ _ (add_le_add_rightM M h1) (M.add_le_add_left b c d h2)

private theorem neg_le_negM {a b : α} (h : a ≤ₘ b) : M.neg b ≤ₘ M.neg a := by
  have h1 := add_le_add_rightM M h (c := M.neg a +ₘ M.neg b)
  have hl : (a +ₘ (M.neg a +ₘ M.neg b)) = M.neg b := by
    rw [← M.add_assoc, M.add_neg, zero_addM M]
  have hr : (b +ₘ (M.neg a +ₘ M.neg b)) = M.neg a := by
    rw [M.add_comm (M.neg a) (M.neg b), ← M.add_assoc, M.add_neg, zero_addM M]
  rwa [hl, hr] at h1

private theorem sub_le_subM {a b c d : α} (h1 : a ≤ₘ b) (h2 : d ≤ₘ c) :
    subM M a c ≤ₘ subM M b d :=
  add_le_addM M h1 (neg_le_negM M h2)

private theorem mul_lt_mul_of_pos_rightM {a b c : α} (hc : Zₘ <ₘ c) (h : a <ₘ b) :
    (a *ₘ c) <ₘ (b *ₘ c) := by
  rw [M.mul_comm a c, M.mul_comm b c]
  exact M.mul_lt_mul_of_pos_left c a b hc h

private theorem mul_le_mul_of_nonneg_rightM {a b c : α} (hc : Zₘ ≤ₘ c) (h : a ≤ₘ b) :
    (a *ₘ c) ≤ₘ (b *ₘ c) := by
  rw [M.mul_comm a c, M.mul_comm b c]
  exact M.mul_le_mul_of_nonneg_left c a b hc h

private theorem sub_pos_of_ltM {a b : α} (h : a <ₘ b) : Zₘ <ₘ subM M b a := by
  have h1 := add_lt_add_rightM M h (c := M.neg a)
  rw [M.add_neg] at h1
  exact h1

private theorem ofNatM_add (a b : Nat) : ofNatM M (a + b) = ofNatM M a +ₘ ofNatM M b := by
  induction b with
  | zero => simp [ofNatM, M.add_zero]
  | succ b ih => simp [ofNatM, ih, M.add_assoc]

private theorem ofNatM_mul (a b : Nat) : ofNatM M (a * b) = ofNatM M a *ₘ ofNatM M b := by
  induction b with
  | zero => simp [ofNatM, mul_zeroM M]
  | succ b ih =>
      rw [Nat.mul_succ, ofNatM_add M, ih, ofNatM, M.mul_add, M.mul_one]

private theorem ofNatM_pos {n : Nat} (h : 0 < n) : Zₘ <ₘ ofNatM M n := by
  induction n with
  | zero => cases h
  | succ n ih =>
      cases n with
      | zero => simpa [ofNatM, zero_addM M] using zero_lt_oneM M
      | succ k =>
          have hprev := ih (Nat.succ_pos k)
          have h1 := add_lt_add_rightM M (zero_lt_oneM M) (c := ofNatM M (k + 1))
          rw [zero_addM M, M.add_comm Iₘ] at h1
          exact M.lt_trans _ _ _ hprev h1

private theorem ofNatM_lt_ofNatM {a b : Nat} (h : a < b) : ofNatM M a <ₘ ofNatM M b := by
  induction h with
  | refl =>
      have := add_lt_add_rightM M (zero_lt_oneM M) (c := ofNatM M a)
      rwa [zero_addM M, M.add_comm Iₘ] at this
  | @step m _ ih =>
      have h1 := add_lt_add_rightM M (zero_lt_oneM M) (c := ofNatM M m)
      rw [zero_addM M, M.add_comm Iₘ] at h1
      exact M.lt_trans _ _ _ ih h1

private theorem ofNatM_le_ofNatM {a b : Nat} (h : a ≤ b) : ofNatM M a ≤ₘ ofNatM M b := by
  rcases Nat.lt_or_eq_of_le h with hlt | heq
  · exact M.le_of_lt _ _ (ofNatM_lt_ofNatM M hlt)
  · subst heq; exact M.le_refl _

private theorem ofFracM_pos {p q : Nat} (hp : 0 < p) (hq : 0 < q) : Zₘ <ₘ ofFracM M p q :=
  div_posM M (ofNatM_pos M hp) (ofNatM_pos M hq)

private theorem ofFracM_le_of_mul_le {a b c d : Nat} (hb : 0 < b) (hd : 0 < d)
    (h : a * d ≤ c * b) : ofFracM M a b ≤ₘ ofFracM M c d := by
  have hb_pos : Zₘ <ₘ ofNatM M b := ofNatM_pos M hb
  have hd_pos : Zₘ <ₘ ofNatM M d := ofNatM_pos M hd
  have hm : (ofNatM M a *ₘ ofNatM M d) ≤ₘ (ofNatM M c *ₘ ofNatM M b) := by
    rw [← ofNatM_mul M, ← ofNatM_mul M]
    exact ofNatM_le_ofNatM M h
  have hinv := M.le_of_lt _ _ (mul_posM M (inv_posM M hb_pos) (inv_posM M hd_pos))
  have hmul := mul_le_mul_of_nonneg_rightM M hinv hm
  have hl : ((ofNatM M a *ₘ ofNatM M d) *ₘ (M.inv (ofNatM M b) *ₘ M.inv (ofNatM M d))) =
      ofFracM M a b := by
    dsimp [ofFracM, divM]
    rw [M.mul_assoc (ofNatM M a),
        M.mul_comm (ofNatM M d) (M.inv (ofNatM M b) *ₘ M.inv (ofNatM M d)),
        M.mul_assoc (M.inv (ofNatM M b)) (M.inv (ofNatM M d)) (ofNatM M d),
        inv_mulM M (ne_zero_of_posM M hd_pos), M.mul_one]
  have hr : ((ofNatM M c *ₘ ofNatM M b) *ₘ (M.inv (ofNatM M b) *ₘ M.inv (ofNatM M d))) =
      ofFracM M c d := by
    dsimp [ofFracM, divM]
    rw [M.mul_comm (M.inv (ofNatM M b)) (M.inv (ofNatM M d)),
        M.mul_assoc (ofNatM M c),
        M.mul_comm (ofNatM M b) (M.inv (ofNatM M d) *ₘ M.inv (ofNatM M b)),
        M.mul_assoc (M.inv (ofNatM M d)) (M.inv (ofNatM M b)) (ofNatM M b),
        inv_mulM M (ne_zero_of_posM M hb_pos), M.mul_one]
  rwa [hl, hr] at hmul

private theorem ofFracM_lt_of_mul_lt {a b c d : Nat} (hb : 0 < b) (hd : 0 < d)
    (h : a * d < c * b) : ofFracM M a b <ₘ ofFracM M c d := by
  have hb_pos : Zₘ <ₘ ofNatM M b := ofNatM_pos M hb
  have hd_pos : Zₘ <ₘ ofNatM M d := ofNatM_pos M hd
  have hm : (ofNatM M a *ₘ ofNatM M d) <ₘ (ofNatM M c *ₘ ofNatM M b) := by
    rw [← ofNatM_mul M, ← ofNatM_mul M]
    exact ofNatM_lt_ofNatM M h
  have hinv := mul_posM M (inv_posM M hb_pos) (inv_posM M hd_pos)
  have hmul := mul_lt_mul_of_pos_rightM M hinv hm
  have hl : ((ofNatM M a *ₘ ofNatM M d) *ₘ (M.inv (ofNatM M b) *ₘ M.inv (ofNatM M d))) =
      ofFracM M a b := by
    dsimp [ofFracM, divM]
    rw [M.mul_assoc (ofNatM M a),
        M.mul_comm (ofNatM M d) (M.inv (ofNatM M b) *ₘ M.inv (ofNatM M d)),
        M.mul_assoc (M.inv (ofNatM M b)) (M.inv (ofNatM M d)) (ofNatM M d),
        inv_mulM M (ne_zero_of_posM M hd_pos), M.mul_one]
  have hr : ((ofNatM M c *ₘ ofNatM M b) *ₘ (M.inv (ofNatM M b) *ₘ M.inv (ofNatM M d))) =
      ofFracM M c d := by
    dsimp [ofFracM, divM]
    rw [M.mul_comm (M.inv (ofNatM M b)) (M.inv (ofNatM M d)),
        M.mul_assoc (ofNatM M c),
        M.mul_comm (ofNatM M b) (M.inv (ofNatM M d) *ₘ M.inv (ofNatM M b)),
        M.mul_assoc (M.inv (ofNatM M d)) (M.inv (ofNatM M b)) (ofNatM M b),
        inv_mulM M (ne_zero_of_posM M hb_pos), M.mul_one]
  rwa [hl, hr] at hmul

private theorem ofFracM_add (a b c d : Nat) (hb : 0 < b) (hd : 0 < d) :
    (ofFracM M a b +ₘ ofFracM M c d) = ofFracM M (a * d + c * b) (b * d) := by
  have hb_ne : ofNatM M b ≠ Zₘ := ne_zero_of_posM M (ofNatM_pos M hb)
  have hd_ne : ofNatM M d ≠ Zₘ := ne_zero_of_posM M (ofNatM_pos M hd)
  have hbd_ne : ofNatM M (b * d) ≠ Zₘ := by
    rw [ofNatM_mul M]
    exact ne_zero_of_posM M (mul_posM M (ofNatM_pos M hb) (ofNatM_pos M hd))
  have hclear : ((ofFracM M a b +ₘ ofFracM M c d) *ₘ ofNatM M (b * d)) =
      ofNatM M (a * d + c * b) := by
    rw [add_mulM M, ofNatM_mul M, ofNatM_add M, ofNatM_mul M, ofNatM_mul M]
    dsimp [ofFracM, divM]
    congr 1
    · rw [M.mul_assoc (ofNatM M a),
          ← M.mul_assoc (M.inv (ofNatM M b)) (ofNatM M b) (ofNatM M d),
          inv_mulM M hb_ne, one_mulM M]
    · rw [M.mul_comm (ofNatM M b) (ofNatM M d),
          M.mul_assoc (ofNatM M c),
          ← M.mul_assoc (M.inv (ofNatM M d)) (ofNatM M d) (ofNatM M b),
          inv_mulM M hd_ne, one_mulM M]
  have h := congrArg (fun x => x *ₘ M.inv (ofNatM M (b * d))) hclear
  rw [M.mul_assoc, M.mul_inv _ hbd_ne, M.mul_one] at h
  exact h

private theorem ofFracM_sub (a b c d : Nat) (hb : 0 < b) (hd : 0 < d) (hle : c * b ≤ a * d) :
    subM M (ofFracM M a b) (ofFracM M c d) = ofFracM M (a * d - c * b) (b * d) := by
  have hadd : (ofFracM M (a * d - c * b) (b * d) +ₘ ofFracM M c d) = ofFracM M a b := by
    rw [ofFracM_add M _ _ _ _ (Nat.mul_pos hb hd) hd]
    have hbd_ne : ofNatM M (b * d) ≠ Zₘ := ne_zero_of_posM M (ofNatM_pos M (Nat.mul_pos hb hd))
    have hb_ne : ofNatM M b ≠ Zₘ := ne_zero_of_posM M (ofNatM_pos M hb)
    have hbdd_ne : ofNatM M (b * d * d) ≠ Zₘ :=
      ne_zero_of_posM M (ofNatM_pos M (Nat.mul_pos (Nat.mul_pos hb hd) hd))
    have hnum : (a * d - c * b) * d + c * (b * d) = a * (d * d) := by
      rw [Nat.sub_mul]
      have hsub : c * b * d ≤ a * d * d := Nat.mul_le_mul_right d hle
      have hc : c * (b * d) = c * b * d := by rw [Nat.mul_assoc]
      have ha : a * (d * d) = a * d * d := by rw [Nat.mul_assoc]
      rw [hc, ha, Nat.sub_add_cancel hsub]
    rw [hnum]
    dsimp [ofFracM, divM]
    have h1 : (ofNatM M (a * (d * d)) *ₘ M.inv (ofNatM M (b * d * d))) =
        (ofNatM M a *ₘ M.inv (ofNatM M b)) := by
      have hd_pos := ofNatM_pos M hd
      have hdd_ne : ofNatM M (d * d) ≠ Zₘ := ne_zero_of_posM M (ofNatM_pos M (Nat.mul_pos hd hd))
      have heq_den : b * d * d = b * (d * d) := by rw [Nat.mul_assoc]
      rw [heq_den, ofNatM_mul M a (d * d), ofNatM_mul M b (d * d)]
      have hinv_mul : M.inv (ofNatM M b *ₘ ofNatM M (d * d)) =
          M.inv (ofNatM M b) *ₘ M.inv (ofNatM M (d * d)) := by
        have h := M.mul_inv (ofNatM M b *ₘ ofNatM M (d * d))
          (by rw [← ofNatM_mul M]; exact ne_zero_of_posM M (ofNatM_pos M (Nat.mul_pos hb (Nat.mul_pos hd hd))))
        have hchk : ((ofNatM M b *ₘ ofNatM M (d * d)) *ₘ
            (M.inv (ofNatM M b) *ₘ M.inv (ofNatM M (d * d)))) = Iₘ := by
          rw [M.mul_assoc (ofNatM M b),
              M.mul_comm (ofNatM M (d * d)),
              M.mul_assoc (M.inv (ofNatM M b)) (M.inv (ofNatM M (d * d))) (ofNatM M (d * d)),
              inv_mulM M hdd_ne, M.mul_one, M.mul_inv _ hb_ne]
        have h2 := congrArg (fun x => M.inv (ofNatM M b *ₘ ofNatM M (d * d)) *ₘ x) hchk
        rw [← M.mul_assoc, inv_mulM M
          (by rw [← ofNatM_mul M]; exact ne_zero_of_posM M (ofNatM_pos M (Nat.mul_pos hb (Nat.mul_pos hd hd)))),
          one_mulM M, M.mul_one] at h2
        exact h2.symm
      rw [hinv_mul,
          M.mul_assoc (ofNatM M a),
          M.mul_comm (ofNatM M (d * d)),
          M.mul_assoc (M.inv (ofNatM M b)) (M.inv (ofNatM M (d * d))) (ofNatM M (d * d)),
          inv_mulM M hdd_ne, M.mul_one]
    exact h1
  have h := congrArg (fun x => subM M x (ofFracM M c d)) hadd
  dsimp [subM] at h
  rw [M.add_assoc, M.add_neg, M.add_zero] at h
  exact h.symm

private theorem ofQM_add (a b : QNat) : (ofQM M a +ₘ ofQM M b) = ofQM M (a.add b) := by
  exact ofFracM_add M a.num a.den b.num b.den a.hden b.hden

private theorem ofQM_sub (a b : QNat) (hle : b.num * a.den ≤ a.num * b.den) :
    subM M (ofQM M a) (ofQM M b) = ofQM M (a.sub b) := by
  exact ofFracM_sub M a.num a.den b.num b.den a.hden b.hden hle

private theorem ofQM_mulNat (c : Nat) (a : QNat) :
    (ofNatM M c *ₘ ofQM M a) = ofQM M (QNat.mulNat c a) := by
  dsimp [ofQM, ofFracM, divM, QNat.mulNat]
  rw [ofNatM_mul M, M.mul_assoc]

private theorem ofQM_le_of_leB {a b : QNat} (h : QNat.leB a b = true) :
    ofQM M a ≤ₘ ofQM M b := by
  dsimp [QNat.leB] at h
  exact ofFracM_le_of_mul_le M a.hden b.hden (of_decide_eq_true h)

private theorem ln_mulM {a b : α} (ha : Zₘ <ₘ a) (hb : Zₘ <ₘ b) :
    M.ln (a *ₘ b) = M.ln a +ₘ M.ln b := by
  have h := congrArg M.ln (M.exp_add (M.ln a) (M.ln b))
  rw [M.exp_ln a ha, M.exp_ln b hb, M.ln_exp] at h
  exact h.symm

private theorem ln_oneM : M.ln Iₘ = Zₘ := by
  have h := M.ln_exp Zₘ
  rwa [M.exp_zero] at h

private theorem ln_divM {a b : α} (ha : Zₘ <ₘ a) (hb : Zₘ <ₘ b) :
    M.ln (divM M a b) = subM M (M.ln a) (M.ln b) := by
  have h1 : a = divM M a b *ₘ b := by
    dsimp [divM]
    rw [M.mul_assoc, inv_mulM M (ne_zero_of_posM M hb), M.mul_one]
  have hln := congrArg M.ln h1
  rw [ln_mulM M (div_posM M ha hb) hb] at hln
  have h2 := congrArg (fun x => subM M x (M.ln b)) hln
  dsimp [subM] at h2
  rw [M.add_assoc, M.add_neg, M.add_zero] at h2
  exact h2.symm

private theorem ln_nat_powM (a : Nat) (ha : 0 < a) (k : Nat) :
    M.ln (ofNatM M (a ^ k)) = ofNatM M k *ₘ M.ln (ofNatM M a) := by
  induction k with
  | zero =>
      simp only [Nat.pow_zero, ofNatM, zero_addM M, ln_oneM M, zero_mulM M]
  | succ k ih =>
      rw [Nat.pow_succ, ofNatM_mul M,
          ln_mulM M (ofNatM_pos M (Nat.pow_pos ha)) (ofNatM_pos M ha),
          ih, ofNatM, add_mulM M, one_mulM M]

private theorem exp_strictMonoM {a b : α} (h : a <ₘ b) : M.exp a <ₘ M.exp b := by
  have hpos : Zₘ <ₘ subM M b a := sub_pos_of_ltM M h
  have hne : subM M b a ≠ Zₘ := ne_zero_of_posM M hpos
  have h1 := M.one_add_lt_exp (subM M b a) hne
  have hgt1 : Iₘ <ₘ M.exp (subM M b a) := by
    have ha := M.add_lt_add_left Iₘ Zₘ (subM M b a) hpos
    rw [M.add_zero] at ha
    exact M.lt_trans _ _ _ ha h1
  have hm := M.mul_lt_mul_of_pos_left (M.exp a) Iₘ (M.exp (subM M b a)) (M.exp_pos a) hgt1
  rw [M.mul_one, ← M.exp_add] at hm
  have heq : (a +ₘ subM M b a) = b := by
    dsimp [subM]
    rw [M.add_comm b (M.neg a), ← M.add_assoc, M.add_neg, zero_addM M]
  rwa [heq] at hm

private theorem ln_strictMonoM {a b : α} (ha : Zₘ <ₘ a) (hb : Zₘ <ₘ b) (h : a <ₘ b) :
    M.ln a <ₘ M.ln b := by
  rcases M.le_total (M.ln a) (M.ln b) with hle | hle
  · rcases M.lt_or_eq_of_le _ _ hle with hlt | heq
    · exact hlt
    · have := congrArg M.exp heq
      rw [M.exp_ln a ha, M.exp_ln b hb] at this
      subst this; exact False.elim (M.lt_irrefl _ h)
  · rcases M.lt_or_eq_of_le _ _ hle with hlt | heq
    · have := exp_strictMonoM M hlt
      rw [M.exp_ln b hb, M.exp_ln a ha] at this
      exact False.elim (M.lt_irrefl _ (M.lt_trans _ _ _ h this))
    · have := congrArg M.exp heq
      rw [M.exp_ln b hb, M.exp_ln a ha] at this
      subst this; exact False.elim (M.lt_irrefl _ h)

private theorem ln_le_of_leM {a b : α} (ha : Zₘ <ₘ a) (hb : Zₘ <ₘ b) (h : a ≤ₘ b) :
    M.ln a ≤ₘ M.ln b := by
  rcases M.lt_or_eq_of_le _ _ h with hlt | heq
  · exact M.le_of_lt _ _ (ln_strictMonoM M ha hb hlt)
  · subst heq; exact M.le_refl _

private theorem ln_lt_sub_oneM {t : α} (ht : Zₘ <ₘ t) (hne : t ≠ Iₘ) :
    M.ln t <ₘ subM M t Iₘ := by
  have hlne : M.ln t ≠ Zₘ := by
    intro h0
    have := congrArg M.exp h0
    rw [M.exp_ln t ht, M.exp_zero] at this
    exact hne this
  have h1 : (Iₘ +ₘ M.ln t) <ₘ M.exp (M.ln t) := M.one_add_lt_exp (M.ln t) hlne
  rw [M.exp_ln t ht] at h1
  have h2 := add_lt_add_rightM M h1 (c := M.neg Iₘ)
  have hl : ((Iₘ +ₘ M.ln t) +ₘ M.neg Iₘ) = M.ln t := by
    rw [M.add_comm Iₘ, M.add_assoc, M.add_neg, M.add_zero]
  simpa [subM, hl] using h2

private theorem neg_mul_eqM (a b : α) : (M.neg a *ₘ b) = M.neg (a *ₘ b) := by
  have e : (a *ₘ b) +ₘ (M.neg a *ₘ b) = Zₘ := by
    rw [← add_mulM M, M.add_neg, zero_mulM M]
  have e2 := congrArg (fun x => M.add (M.neg (a *ₘ b)) x) e
  simpa [← M.add_assoc, neg_addM M, zero_addM M, M.add_zero] using e2

private theorem mul_neg_eqM (a b : α) : (a *ₘ M.neg b) = M.neg (a *ₘ b) := by
  rw [M.mul_comm a (M.neg b), neg_mul_eqM M, M.mul_comm b a]

/-- Zero-calculus proof: `f(u) = ln u / u` is strictly decreasing on `[e, +inf)`. -/
theorem ln_div_self_strictDec {u v : α} (he : M.exp Iₘ ≤ₘ u) (huv : u <ₘ v) :
    divM M (M.ln v) v <ₘ divM M (M.ln u) u := by
  have hu : Zₘ <ₘ u := M.lt_of_lt_of_le _ _ _ (M.exp_pos Iₘ) he
  have hv : Zₘ <ₘ v := M.lt_trans _ _ _ hu huv
  have hlnu_ge1 : Iₘ ≤ₘ M.ln u := by
    have := ln_le_of_leM M (M.exp_pos Iₘ) hu he
    rwa [M.ln_exp] at this
  let t := divM M v u
  have ht_pos : Zₘ <ₘ t := div_posM M hv hu
  have ht_gt1 : Iₘ <ₘ t := by
    have := mul_lt_mul_of_pos_rightM M (inv_posM M hu) huv
    rwa [M.mul_inv u (ne_zero_of_posM M hu)] at this
  have ht_ne1 : t ≠ Iₘ := fun h => M.lt_irrefl _ (h ▸ ht_gt1)
  have hstep1 : M.ln t <ₘ subM M t Iₘ := ln_lt_sub_oneM M ht_pos ht_ne1
  have hsub_pos : Zₘ ≤ₘ subM M t Iₘ := M.le_of_lt _ _ (sub_pos_of_ltM M ht_gt1)
  have hstep2 : subM M t Iₘ ≤ₘ (subM M t Iₘ *ₘ M.ln u) := by
    have := M.mul_le_mul_of_nonneg_left (subM M t Iₘ) Iₘ (M.ln u) hsub_pos hlnu_ge1
    rwa [M.mul_one] at this
  have hlnt : M.ln t <ₘ (subM M t Iₘ *ₘ M.ln u) := M.lt_of_lt_of_le _ _ _ hstep1 hstep2
  have hmul := M.mul_lt_mul_of_pos_left u _ _ hu hlnt
  have htu : (u *ₘ subM M t Iₘ) = subM M v u := by
    dsimp [subM, t, divM]
    rw [M.mul_add, mul_neg_eqM M, M.mul_one]
    congr 1
    rw [M.mul_comm v (M.inv u), ← M.mul_assoc, M.mul_inv u (ne_zero_of_posM M hu), one_mulM M]
  have hrhs : (u *ₘ (subM M t Iₘ *ₘ M.ln u)) = subM M (v *ₘ M.ln u) (u *ₘ M.ln u) := by
    rw [← M.mul_assoc, htu]
    dsimp [subM]
    rw [add_mulM M, neg_mul_eqM M]
  have hln_v : M.ln v = M.ln u +ₘ M.ln t := by
    have heq : v = u *ₘ t := by
      dsimp [t, divM]
      rw [M.mul_comm v (M.inv u), ← M.mul_assoc, M.mul_inv u (ne_zero_of_posM M hu), one_mulM M]
    rw [heq, ln_mulM M hu ht_pos]
  rw [hrhs] at hmul
  have hadd := M.add_lt_add_left (u *ₘ M.ln u) _ _ hmul
  have hlhs_eq : ((u *ₘ M.ln u) +ₘ (u *ₘ M.ln t)) = (u *ₘ M.ln v) := by
    rw [← M.mul_add, ← hln_v]
  have hrhs_eq : ((u *ₘ M.ln u) +ₘ subM M (v *ₘ M.ln u) (u *ₘ M.ln u)) = (v *ₘ M.ln u) := by
    dsimp [subM]
    rw [M.add_comm (v *ₘ M.ln u), ← M.add_assoc, M.add_neg, zero_addM M]
  rw [hlhs_eq, hrhs_eq] at hadd
  have hinv := mul_posM M (inv_posM M hu) (inv_posM M hv)
  have hdiv := mul_lt_mul_of_pos_rightM M hinv hadd
  have hdl : ((u *ₘ M.ln v) *ₘ (M.inv u *ₘ M.inv v)) = divM M (M.ln v) v := by
    dsimp [divM]
    rw [M.mul_assoc u (M.ln v),
        M.mul_comm (M.ln v) (M.inv u *ₘ M.inv v),
        ← M.mul_assoc u (M.inv u *ₘ M.inv v),
        ← M.mul_assoc u (M.inv u),
        M.mul_inv u (ne_zero_of_posM M hu), one_mulM M, M.mul_comm]
  have hdr : ((v *ₘ M.ln u) *ₘ (M.inv u *ₘ M.inv v)) = divM M (M.ln u) u := by
    dsimp [divM]
    rw [M.mul_comm (M.inv u) (M.inv v),
        M.mul_assoc v (M.ln u),
        M.mul_comm (M.ln u) (M.inv v *ₘ M.inv u),
        ← M.mul_assoc v (M.inv v *ₘ M.inv u),
        ← M.mul_assoc v (M.inv v),
        M.mul_inv v (ne_zero_of_posM M hv), one_mulM M, M.mul_comm]
  rwa [hdl, hdr] at hdiv

/-- Zero-calculus proof: `f(u) = ln u / u` is strictly increasing on `(0, e]`. -/
theorem ln_div_self_strictInc {u v : α} (hu : Zₘ <ₘ u) (huv : u <ₘ v) (hve : v ≤ₘ M.exp Iₘ) :
    divM M (M.ln u) u <ₘ divM M (M.ln v) v := by
  have hv : Zₘ <ₘ v := M.lt_trans _ _ _ hu huv
  have hlnv_le1 : M.ln v ≤ₘ Iₘ := by
    have := ln_le_of_leM M hv (M.exp_pos Iₘ) hve
    rwa [M.ln_exp] at this
  let s := divM M u v
  have hs_pos : Zₘ <ₘ s := div_posM M hu hv
  have hs_lt1 : s <ₘ Iₘ := by
    have := mul_lt_mul_of_pos_rightM M (inv_posM M hv) huv
    rwa [M.mul_inv v (ne_zero_of_posM M hv)] at this
  have hs_ne1 : s ≠ Iₘ := fun h => M.lt_irrefl _ (h ▸ hs_lt1)
  have hstep1 : M.ln s <ₘ subM M s Iₘ := ln_lt_sub_oneM M hs_pos hs_ne1
  have h1s_pos : Zₘ ≤ₘ subM M Iₘ s := M.le_of_lt _ _ (sub_pos_of_ltM M hs_lt1)
  have hstep2 : (subM M Iₘ s *ₘ M.ln v) ≤ₘ subM M Iₘ s := by
    have := M.mul_le_mul_of_nonneg_left (subM M Iₘ s) (M.ln v) Iₘ h1s_pos hlnv_le1
    rwa [M.mul_one] at this
  have hneg_lt : subM M Iₘ s <ₘ M.neg (M.ln s) := by
    have h1 := M.add_lt_add_left (M.neg (M.ln s)) _ _ hstep1
    rw [neg_addM M] at h1
    have h2 := add_lt_add_rightM M h1 (c := M.neg (subM M s Iₘ))
    rw [M.add_assoc, M.add_neg, M.add_zero, zero_addM M] at h2
    have hneg_sub : M.neg (subM M s Iₘ) = subM M Iₘ s := by
      have e : subM M s Iₘ +ₘ subM M Iₘ s = Zₘ := by
        dsimp [subM]
        rw [M.add_assoc s (M.neg Iₘ), M.add_comm Iₘ (M.neg s),
            ← M.add_assoc (M.neg Iₘ) (M.neg s) Iₘ,
            M.add_comm (M.neg Iₘ) (M.neg s),
            M.add_assoc (M.neg s) (M.neg Iₘ) Iₘ,
            neg_addM M, M.add_zero, M.add_neg]
      have e2 := congrArg (fun x => M.add (M.neg (subM M s Iₘ)) x) e
      simpa [← M.add_assoc, neg_addM M, zero_addM M, M.add_zero] using e2.symm
    rwa [hneg_sub] at h2
  have hlns_lt : (subM M Iₘ s *ₘ M.ln v) <ₘ M.neg (M.ln s) :=
    M.lt_of_le_of_lt _ _ _ hstep2 hneg_lt
  have hmul := M.mul_lt_mul_of_pos_left v _ _ hv hlns_lt
  have hsu : (v *ₘ subM M Iₘ s) = subM M v u := by
    dsimp [subM, s, divM]
    rw [M.mul_add, M.mul_one, mul_neg_eqM M]
    congr 1
    rw [M.mul_comm u (M.inv v), ← M.mul_assoc, M.mul_inv v (ne_zero_of_posM M hv), one_mulM M]
  have hlhs : (v *ₘ (subM M Iₘ s *ₘ M.ln v)) = subM M (v *ₘ M.ln v) (u *ₘ M.ln v) := by
    rw [← M.mul_assoc, hsu]
    dsimp [subM]
    rw [add_mulM M, neg_mul_eqM M]
  have hln_u : M.ln u = M.ln v +ₘ M.ln s := by
    have heq : u = v *ₘ s := by
      dsimp [s, divM]
      rw [M.mul_comm u (M.inv v), ← M.mul_assoc, M.mul_inv v (ne_zero_of_posM M hv), one_mulM M]
    rw [heq, ln_mulM M hv hs_pos]
  have hrhs_eq : (v *ₘ M.neg (M.ln s)) = subM M (v *ₘ M.ln v) (v *ₘ M.ln u) := by
    rw [mul_neg_eqM M]
    have e : M.ln s = subM M (M.ln u) (M.ln v) := by
      have := congrArg (fun x => M.add (M.neg (M.ln v)) x) hln_u
      dsimp [subM]
      rw [M.add_comm (M.ln u)]
      simpa [← M.add_assoc, neg_addM M, zero_addM M] using this.symm
    rw [e]; dsimp [subM]
    rw [M.mul_add, mul_neg_eqM M]
    have hnn : ∀ x : α, M.neg (M.neg x) = x := by
      intro x
      have e := congrArg (fun y => M.add x y) (M.add_neg (M.neg x))
      rw [← M.add_assoc, M.add_neg, zero_addM M, M.add_zero] at e
      exact e
    have hneg_add : ∀ x y : α, M.neg (x +ₘ y) = (M.neg x +ₘ M.neg y) := by
      intro x y
      have e : (x +ₘ y) +ₘ (M.neg x +ₘ M.neg y) = Zₘ := by
        rw [M.add_assoc x y, M.add_comm (M.neg x) (M.neg y),
            ← M.add_assoc y (M.neg y) (M.neg x), M.add_neg, zero_addM M, M.add_neg]
      have e2 := congrArg (fun z => M.add (M.neg (x +ₘ y)) z) e
      rw [← M.add_assoc, neg_addM M, zero_addM M, M.add_zero] at e2
      exact e2.symm
    rw [hneg_add, hnn, M.add_comm]
  rw [hlhs, hrhs_eq] at hmul
  have hadd := M.add_lt_add_left (v *ₘ M.ln u +ₘ u *ₘ M.ln v) _ _ hmul
  have h1 : (v *ₘ M.ln u +ₘ u *ₘ M.ln v) +ₘ subM M (v *ₘ M.ln v) (u *ₘ M.ln v) =
      (v *ₘ M.ln u +ₘ v *ₘ M.ln v) := by
    dsimp [subM]
    rw [M.add_assoc (v *ₘ M.ln u), M.add_comm (v *ₘ M.ln v),
        ← M.add_assoc (u *ₘ M.ln v), M.add_neg, zero_addM M]
  have h2 : (v *ₘ M.ln u +ₘ u *ₘ M.ln v) +ₘ subM M (v *ₘ M.ln v) (v *ₘ M.ln u) =
      (u *ₘ M.ln v +ₘ v *ₘ M.ln v) := by
    dsimp [subM]
    rw [M.add_comm (v *ₘ M.ln u), M.add_assoc (u *ₘ M.ln v),
        M.add_comm (v *ₘ M.ln v), ← M.add_assoc (v *ₘ M.ln u), M.add_neg, zero_addM M]
  rw [h1, h2] at hadd
  have hadd2 := add_lt_add_rightM M hadd (c := M.neg (v *ₘ M.ln v))
  rw [M.add_assoc, M.add_neg, M.add_zero, M.add_assoc, M.add_neg, M.add_zero] at hadd2
  have hinv := mul_posM M (inv_posM M hu) (inv_posM M hv)
  have hdiv := mul_lt_mul_of_pos_rightM M hinv hadd2
  have hdl : ((v *ₘ M.ln u) *ₘ (M.inv u *ₘ M.inv v)) = divM M (M.ln u) u := by
    dsimp [divM]
    rw [M.mul_comm (M.inv u) (M.inv v),
        M.mul_assoc v (M.ln u),
        M.mul_comm (M.ln u) (M.inv v *ₘ M.inv u),
        ← M.mul_assoc v (M.inv v *ₘ M.inv u),
        ← M.mul_assoc v (M.inv v),
        M.mul_inv v (ne_zero_of_posM M hv), one_mulM M, M.mul_comm]
  have hdr : ((u *ₘ M.ln v) *ₘ (M.inv u *ₘ M.inv v)) = divM M (M.ln v) v := by
    dsimp [divM]
    rw [M.mul_assoc u (M.ln v),
        M.mul_comm (M.ln v) (M.inv u *ₘ M.inv v),
        ← M.mul_assoc u (M.inv u *ₘ M.inv v),
        ← M.mul_assoc u (M.inv u),
        M.mul_inv u (ne_zero_of_posM M hu), one_mulM M, M.mul_comm]
  rwa [hdl, hdr] at hdiv

/-- Unimodality corollary (no bound on `e^e` needed!):
    for all `1 < a <= k <= b`, `w(a) <= w(k) ∨ w(b) <= w(k)`. -/
theorem wM_ge_endpoint {a k b : α} (ha_gt1 : Iₘ <ₘ a) (hak : a ≤ₘ k) (hkb : k ≤ₘ b) :
    wM M a ≤ₘ wM M k ∨ wM M b ≤ₘ wM M k := by
  have ha_pos : Zₘ <ₘ a := M.lt_trans _ _ _ (zero_lt_oneM M) ha_gt1
  have hk_pos : Zₘ <ₘ k := M.lt_of_lt_of_le _ _ _ ha_pos hak
  have hb_pos : Zₘ <ₘ b := M.lt_of_lt_of_le _ _ _ hk_pos hkb
  have hlna_pos : Zₘ <ₘ M.ln a := by
    have := ln_strictMonoM M (zero_lt_oneM M) ha_pos ha_gt1
    rwa [ln_oneM M] at this
  have hln_ak : M.ln a ≤ₘ M.ln k := ln_le_of_leM M ha_pos hk_pos hak
  have hln_kb : M.ln k ≤ₘ M.ln b := ln_le_of_leM M hk_pos hb_pos hkb
  rcases M.le_total (M.ln k) (M.exp Iₘ) with hle | hge
  · left
    rcases M.lt_or_eq_of_le _ _ hln_ak with hlt | heq
    · exact M.le_of_lt _ _ (ln_div_self_strictInc M hlna_pos hlt hle)
    · dsimp [wM]; rw [heq]; exact M.le_refl _
  · right
    rcases M.lt_or_eq_of_le _ _ hln_kb with hlt | heq
    · exact M.le_of_lt _ _ (ln_div_self_strictDec M hge hlt)
    · dsimp [wM]; rw [heq]; exact M.le_refl _

/-! ## Section 3: Lifted certified `atanh` bounds for `P_6 = 30030` and `P_4 = 210` -/

private theorem atanh_lo_le (p q N : Nat) (hp : 0 < p) (hq : 0 < q) (hqp : q < p) :
    ofQM M (atanhLoQ p q N hp hq) ≤ₘ M.ln (ofFracM M p q) := by
  exact M.atanh_lower p q N hp hq hqp (ofNatM M) rfl (fun _ => rfl)

private theorem atanh_le_hi (p q N : Nat) (hp : 0 < p) (hq : 0 < q) (hqp : q < p) :
    M.ln (ofFracM M p q) ≤ₘ ofQM M (atanhHiQ p q N hp hq) := by
  exact M.atanh_upper p q N hp hq hqp (ofNatM M) rfl (fun _ => rfl)

private theorem ln_2_bounds :
    let l2Lo := atanhLoQ 2 1 6 (by decide) (by decide)
    let l2Hi := atanhHiQ 2 1 6 (by decide) (by decide)
    ofQM M l2Lo ≤ₘ M.ln (ofNatM M 2) ∧ M.ln (ofNatM M 2) ≤ₘ ofQM M l2Hi := by
  have heq : ofFracM M 2 1 = ofNatM M 2 := by
    have h1 : ofNatM M 1 = Iₘ := by simp [ofNatM, zero_addM M]
    have hinv1 : M.inv Iₘ = Iₘ := by
      have h := M.mul_inv Iₘ (ne_zero_of_posM M (zero_lt_oneM M))
      rwa [one_mulM M] at h
    dsimp [ofFracM, divM]
    rw [h1, hinv1, M.mul_one]
  refine ⟨?_, ?_⟩
  · have := atanh_lo_le M 2 1 6 (by decide) (by decide) (by decide)
    rwa [heq] at this
  · have := atanh_le_hi M 2 1 6 (by decide) (by decide) (by decide)
    rwa [heq] at this

private theorem ln_pow2_sub_div (m num den N : Nat) (hnum : 0 < num) (hden : 0 < den)
    (hlt : den < num) (heq : num = 2 ^ m) :
    let l2Lo := atanhLoQ 2 1 6 (by decide) (by decide)
    let l2Hi := atanhHiQ 2 1 6 (by decide) (by decide)
    let rLo := atanhLoQ num den N hnum hden
    let rHi := atanhHiQ num den N hnum hden
    subM M (ofQM M (QNat.mulNat m l2Lo)) (ofQM M rHi) ≤ₘ M.ln (ofNatM M den) ∧
    M.ln (ofNatM M den) ≤ₘ subM M (ofQM M (QNat.mulNat m l2Hi)) (ofQM M rLo) := by
  have h2 := ln_2_bounds M
  have hln_eq : M.ln (ofNatM M den) =
      subM M (ofNatM M m *ₘ M.ln (ofNatM M 2)) (M.ln (ofFracM M num den)) := by
    have hdiv_eq : ofNatM M den = divM M (ofNatM M num) (ofFracM M num den) := by
      have hnum_ne : ofNatM M num ≠ Zₘ := ne_zero_of_posM M (ofNatM_pos M hnum)
      have hden_ne : ofNatM M den ≠ Zₘ := ne_zero_of_posM M (ofNatM_pos M hden)
      have hinv_frac : M.inv (ofFracM M num den) = ofFracM M den num := by
        have hmul : ofFracM M num den *ₘ ofFracM M den num = Iₘ := by
          dsimp [ofFracM, divM]
          rw [M.mul_assoc (ofNatM M num),
              M.mul_comm (M.inv (ofNatM M den)),
              M.mul_assoc (ofNatM M den),
              M.mul_comm (M.inv (ofNatM M num)) (M.inv (ofNatM M den)),
              ← M.mul_assoc (ofNatM M den),
              M.mul_inv _ hden_ne, one_mulM M, M.mul_inv _ hnum_ne]
        have h := congrArg (fun x => M.inv (ofFracM M num den) *ₘ x) hmul
        rw [← M.mul_assoc,
            inv_mulM M (ne_zero_of_posM M (ofFracM_pos M hnum hden)),
            one_mulM M, M.mul_one] at h
        exact h.symm
      dsimp [divM]
      rw [hinv_frac]; dsimp [ofFracM, divM]
      rw [M.mul_comm (ofNatM M den), ← M.mul_assoc, M.mul_inv _ hnum_ne, one_mulM M]
    rw [hdiv_eq, ln_divM M (ofNatM_pos M hnum) (ofFracM_pos M hnum hden),
        heq, ln_nat_powM M 2 (by decide) m]
  have hrLo := atanh_lo_le M num den N hnum hden hlt
  have hrHi := atanh_le_hi M num den N hnum hden hlt
  have hm_nonneg : Zₘ ≤ₘ ofNatM M m := by
    cases m with
    | zero => exact M.le_refl _
    | succ k => exact M.le_of_lt _ _ (ofNatM_pos M (Nat.succ_pos k))
  refine ⟨?_, ?_⟩
  · rw [hln_eq, ← ofQM_mulNat M]
    exact sub_le_subM M (M.mul_le_mul_of_nonneg_left _ _ _ hm_nonneg h2.1) hrHi
  · rw [hln_eq, ← ofQM_mulNat M]
    exact sub_le_subM M (M.mul_le_mul_of_nonneg_left _ _ _ hm_nonneg h2.2) hrLo

private theorem ln_pow2_mul_div (m num den N : Nat) (hnum : 0 < num) (hden : 0 < den)
    (hlt : den < num) (q : Nat) (hq : 0 < q) (heq : den = 2 ^ m * q) :
    let l2Lo := atanhLoQ 2 1 6 (by decide) (by decide)
    let l2Hi := atanhHiQ 2 1 6 (by decide) (by decide)
    let rLo := atanhLoQ num den N hnum hden
    let rHi := atanhHiQ num den N hnum hden
    (ofQM M (QNat.mulNat m l2Lo) +ₘ ofQM M rLo) ≤ₘ M.ln (ofFracM M num q) ∧
    M.ln (ofFracM M num q) ≤ₘ (ofQM M (QNat.mulNat m l2Hi) +ₘ ofQM M rHi) := by
  have h2 := ln_2_bounds M
  have hln_eq : M.ln (ofFracM M num q) =
      (ofNatM M m *ₘ M.ln (ofNatM M 2)) +ₘ M.ln (ofFracM M num den) := by
    have hprod : ofFracM M num q = ofNatM M (2 ^ m) *ₘ ofFracM M num den := by
      have hden_ne : ofNatM M den ≠ Zₘ := ne_zero_of_posM M (ofNatM_pos M hden)
      have hq_ne : ofNatM M q ≠ Zₘ := ne_zero_of_posM M (ofNatM_pos M hq)
      have h2m_ne : ofNatM M (2 ^ m) ≠ Zₘ := ne_zero_of_posM M (ofNatM_pos M (Nat.pow_pos (by decide)))
      have hinv_den : M.inv (ofNatM M den) = M.inv (ofNatM M (2 ^ m)) *ₘ M.inv (ofNatM M q) := by
        have hchk : (ofNatM M den *ₘ (M.inv (ofNatM M (2 ^ m)) *ₘ M.inv (ofNatM M q))) = Iₘ := by
          rw [heq, ofNatM_mul M, M.mul_assoc (ofNatM M (2 ^ m)),
              M.mul_comm (ofNatM M q), M.mul_assoc (M.inv (ofNatM M (2 ^ m))),
              inv_mulM M hq_ne, M.mul_one, M.mul_inv _ h2m_ne]
        have h := congrArg (fun x => M.inv (ofNatM M den) *ₘ x) hchk
        rw [← M.mul_assoc, inv_mulM M hden_ne, one_mulM M, M.mul_one] at h
        exact h.symm
      dsimp [ofFracM, divM]
      rw [hinv_den, M.mul_comm (ofNatM M num),
          ← M.mul_assoc (ofNatM M (2 ^ m)),
          M.mul_comm (ofNatM M (2 ^ m)) (ofNatM M num),
          M.mul_assoc (ofNatM M num) (ofNatM M (2 ^ m)),
          ← M.mul_assoc (ofNatM M (2 ^ m)) (M.inv (ofNatM M (2 ^ m))),
          M.mul_inv _ h2m_ne, one_mulM M, M.mul_comm]
    rw [hprod, ln_mulM M (ofNatM_pos M (Nat.pow_pos (by decide))) (ofFracM_pos M hnum hden),
        ln_nat_powM M 2 (by decide) m]
  have hrLo := atanh_lo_le M num den N hnum hden hlt
  have hrHi := atanh_le_hi M num den N hnum hden hlt
  have hm_nonneg : Zₘ ≤ₘ ofNatM M m := by
    cases m with
    | zero => exact M.le_refl _
    | succ k => exact M.le_of_lt _ _ (ofNatM_pos M (Nat.succ_pos k))
  refine ⟨?_, ?_⟩
  · rw [hln_eq, ← ofQM_mulNat M]
    exact add_le_addM M (M.mul_le_mul_of_nonneg_left _ _ _ hm_nonneg h2.1) hrLo
  · rw [hln_eq, ← ofQM_mulNat M]
    exact add_le_addM M (M.mul_le_mul_of_nonneg_left _ _ _ hm_nonneg h2.2) hrHi

private theorem p6_rat_cert :
    let l2Lo := atanhLoQ 2 1 6 (by decide) (by decide)
    let l2Hi := atanhHiQ 2 1 6 (by decide) (by decide)
    let rLo  := atanhLoQ 65536 60063 2 (by decide) (by decide)
    let rHi  := atanhHiQ 65536 60063 2 (by decide) (by decide)
    let m16Lo := QNat.mulNat 16 l2Lo
    let m16Hi := QNat.mulNat 16 l2Hi
    let l60063Lo := m16Lo.sub rHi
    let l60063Hi := m16Hi.sub rLo
    let ll60063Lo := (QNat.mulNat 3 l2Lo).add (atanhLoQ 11003 8000 3 (by decide) (by decide))
    let ll60063Hi := (QNat.mulNat 3 l2Hi).add (atanhHiQ 11004 8000 3 (by decide) (by decide))
    let ll4Lo := atanhLoQ 1386 1000 3 (by decide) (by decide)
    rHi.num * m16Lo.den ≤ m16Lo.num * rHi.den ∧
    rLo.num * m16Hi.den ≤ m16Hi.num * rLo.den ∧
    QNat.leB ⟨11003, 1000, by decide⟩ l60063Lo = true ∧
    QNat.leB l60063Hi ⟨11004, 1000, by decide⟩ = true ∧
    QNat.leB ⟨2398, 1000, by decide⟩ ll60063Lo = true ∧
    QNat.leB ll60063Hi ⟨2399, 1000, by decide⟩ = true ∧
    QNat.leB ⟨1386, 1000, by decide⟩ (QNat.mulNat 2 l2Lo) = true ∧
    QNat.leB (QNat.mulNat 2 l2Hi) ⟨1388, 1000, by decide⟩ = true ∧
    QNat.leB ⟨326, 1000, by decide⟩ ll4Lo = true ∧
    (234 * 1388 ≤ 1000 * 326) ∧
    (1000 * 2399 < 234 * 11003) ∧
    (61 * 11004 < 40 * (7 * 2398)) := by
  decide

private theorem p4_rat_cert :
    let l2Lo := atanhLoQ 2 1 6 (by decide) (by decide)
    let l2Hi := atanhHiQ 2 1 6 (by decide) (by decide)
    let l3Lo := l2Lo.add (atanhLoQ 3 2 4 (by decide) (by decide))
    let l3Hi := l2Hi.add (atanhHiQ 3 2 4 (by decide) (by decide))
    let l6Lo := l2Lo.add l3Lo
    let l6Hi := l2Hi.add l3Hi
    let m9Lo := QNat.mulNat 9 l2Lo
    let m9Hi := QNat.mulNat 9 l2Hi
    let rLo  := atanhLoQ 512 425 3 (by decide) (by decide)
    let rHi  := atanhHiQ 512 425 3 (by decide) (by decide)
    let l425Lo := m9Lo.sub rHi
    let l425Hi := m9Hi.sub rLo
    let ll425Lo := (QNat.mulNat 2 l2Lo).add (atanhLoQ 6052 4000 4 (by decide) (by decide))
    let ll425Hi := (QNat.mulNat 2 l2Hi).add (atanhHiQ 6053 4000 4 (by decide) (by decide))
    let ll6Lo := atanhLoQ 1791 1000 5 (by decide) (by decide)
    rHi.num * m9Lo.den ≤ m9Lo.num * rHi.den ∧
    rLo.num * m9Hi.den ≤ m9Hi.num * rLo.den ∧
    QNat.leB ⟨6052, 1000, by decide⟩ l425Lo = true ∧
    QNat.leB l425Hi ⟨6053, 1000, by decide⟩ = true ∧
    QNat.leB ⟨1800, 1000, by decide⟩ ll425Lo = true ∧
    QNat.leB ll425Hi ⟨1801, 1000, by decide⟩ = true ∧
    QNat.leB ⟨1791, 1000, by decide⟩ l6Lo = true ∧
    QNat.leB l6Hi ⟨1792, 1000, by decide⟩ = true ∧
    QNat.leB ⟨582, 1000, by decide⟩ ll6Lo = true ∧
    (1801 * 1792 < 582 * 6052) ∧
    (743 * 6053 < 500 * (5 * 1800)) := by
  decide

private theorem ofFracM_mul (a b c d : Nat) (hb : 0 < b) (hd : 0 < d) :
    (ofFracM M a b *ₘ ofFracM M c d) = ofFracM M (a * c) (b * d) := by
  dsimp [ofFracM, divM]
  rw [ofNatM_mul M, ofNatM_mul M]
  have hb_ne : ofNatM M b ≠ Zₘ := ne_zero_of_posM M (ofNatM_pos M hb)
  have hd_ne : ofNatM M d ≠ Zₘ := ne_zero_of_posM M (ofNatM_pos M hd)
  have hinv : M.inv (ofNatM M b *ₘ ofNatM M d) = M.inv (ofNatM M b) *ₘ M.inv (ofNatM M d) := by
    have hchk : ((ofNatM M b *ₘ ofNatM M d) *ₘ (M.inv (ofNatM M b) *ₘ M.inv (ofNatM M d))) = Iₘ := by
      rw [M.mul_assoc (ofNatM M b), M.mul_comm (ofNatM M d),
          M.mul_assoc (M.inv (ofNatM M b)), inv_mulM M hd_ne, M.mul_one, M.mul_inv _ hb_ne]
    have h := congrArg (fun z => M.inv (ofNatM M b *ₘ ofNatM M d) *ₘ z) hchk
    rw [← M.mul_assoc, inv_mulM M
      (by rw [← ofNatM_mul M]; exact ne_zero_of_posM M (ofNatM_pos M (Nat.mul_pos hb hd))),
      one_mulM M, M.mul_one] at h
    exact h.symm
  rw [hinv, M.mul_assoc (ofNatM M a),
      M.mul_comm (M.inv (ofNatM M b)) (ofNatM M c *ₘ M.inv (ofNatM M d)),
      M.mul_assoc (ofNatM M c),
      M.mul_comm (M.inv (ofNatM M d)) (M.inv (ofNatM M b)),
      ← M.mul_assoc (ofNatM M a) (ofNatM M c)]

private theorem div_lt_ofFrac {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) {x y : α}
    (hy_pos : Zₘ <ₘ y)
    (hx_hi : x ≤ₘ ofFracM M a b)
    (hy_lo : ofFracM M c d ≤ₘ y)
    (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (hfrac : a * q * d < p * b * c) :
    divM M x y <ₘ ofFracM M p q := by
  have h1 : x ≤ₘ ofFracM M a b := hx_hi
  have h2 : ofFracM M c d ≤ₘ y := hy_lo
  have hmul_rhs : (ofFracM M p q *ₘ ofFracM M c d) ≤ₘ (ofFracM M p q *ₘ y) :=
    M.mul_le_mul_of_nonneg_left _ _ _ (M.le_of_lt _ _ (ofFracM_pos M hp hq)) h2
  have hstrict : ofFracM M a b <ₘ (ofFracM M p q *ₘ ofFracM M c d) := by
    rw [ofFracM_mul M p q c d hq hd]
    exact ofFracM_lt_of_mul_lt M hb (Nat.mul_pos hq hd) (by
      have hL : a * (q * d) = a * q * d := by rw [Nat.mul_assoc]
      have hR : p * c * b = p * b * c := by
        rw [Nat.mul_assoc, Nat.mul_comm c b, ← Nat.mul_assoc]
      rwa [hL, hR])
  have hxy : x <ₘ (ofFracM M p q *ₘ y) :=
    M.lt_of_le_of_lt _ _ _ h1 (M.lt_of_lt_of_le _ _ _ hstrict hmul_rhs)
  have hres := mul_lt_mul_of_pos_rightM M (inv_posM M hy_pos) hxy
  rwa [M.mul_assoc, M.mul_inv y (ne_zero_of_posM M hy_pos), M.mul_one] at hres

private theorem ofFrac_le_div {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) {x y : α}
    (hy_pos : Zₘ <ₘ y)
    (hx_lo : ofFracM M a b ≤ₘ x)
    (hy_hi : y ≤ₘ ofFracM M c d)
    (p q : Nat) (hp : 0 < p) (hq : 0 < q)
    (hfrac : p * b * c < a * q * d) :
    ofFracM M p q <ₘ divM M x y := by
  have hmul_lhs : (ofFracM M p q *ₘ y) ≤ₘ (ofFracM M p q *ₘ ofFracM M c d) :=
    M.mul_le_mul_of_nonneg_left _ _ _ (M.le_of_lt _ _ (ofFracM_pos M hp hq)) hy_hi
  have hstrict : (ofFracM M p q *ₘ ofFracM M c d) <ₘ ofFracM M a b := by
    rw [ofFracM_mul M p q c d hq hd]
    exact ofFracM_lt_of_mul_lt M (Nat.mul_pos hq hd) hb (by
      have hL : p * c * b = p * b * c := by
        rw [Nat.mul_assoc, Nat.mul_comm c b, ← Nat.mul_assoc]
      have hR : a * (q * d) = a * q * d := by rw [Nat.mul_assoc]
      rwa [hL, hR])
  have hxy : (ofFracM M p q *ₘ y) <ₘ x :=
    M.lt_of_le_of_lt _ _ _ hmul_lhs (M.lt_of_lt_of_le _ _ _ hstrict hx_lo)
  have hres := mul_lt_mul_of_pos_rightM M (inv_posM M hy_pos) hxy
  rwa [M.mul_assoc, M.mul_inv y (ne_zero_of_posM M hy_pos), M.mul_one] at hres

/-- End-to-end analytic theorem for `P_6 = 30030`:
    for every `k ∈ [4, 60063]`, `61 / 40 = 1.525 < 7 * w(k)`. -/
theorem P6_uniform_analytic {k : Nat} (hk4 : 4 ≤ k) (hkhi : k ≤ 60063) :
    ofFracM M 61 40 <ₘ (ofNatM M 7 *ₘ wM M (ofNatM M k)) := by
  have hrc := p6_rat_cert
  obtain ⟨hsub1, hsub2, h11003, h11004, h2398, h2399, h1386, h1388, h326, hw4, hw60, h7w⟩ := hrc
  -- ln(60063) ∈ [11003/1000, 11004/1000]
  have hl60 := ln_pow2_sub_div M 16 65536 60063 2 (by decide) (by decide) (by decide) rfl
  have hl60_lo : ofFracM M 11003 1000 ≤ₘ M.ln (ofNatM M 60063) := by
    refine M.le_trans _ _ _ (ofQM_le_of_leB M h11003) ?_
    rw [← ofQM_sub M _ _ hsub1]
    exact hl60.1
  have hl60_hi : M.ln (ofNatM M 60063) ≤ₘ ofFracM M 11004 1000 := by
    refine M.le_trans _ _ _ hl60.2 ?_
    rw [ofQM_sub M _ _ hsub2]
    exact ofQM_le_of_leB M h11004
  -- ln(ln(60063)) ∈ [2398/1000, 2399/1000]
  have hll60_lo_pair := ln_pow2_mul_div M 3 11003 8000 3 (by decide) (by decide) (by decide)
    1000 (by decide) (by decide)
  have hll60_hi_pair := ln_pow2_mul_div M 3 11004 8000 3 (by decide) (by decide) (by decide)
    1000 (by decide) (by decide)
  have hl60_pos : Zₘ <ₘ M.ln (ofNatM M 60063) :=
    M.lt_of_lt_of_le _ _ _ (ofFracM_pos M (by decide) (by decide)) hl60_lo
  have hll60_lo : ofFracM M 2398 1000 ≤ₘ M.ln (M.ln (ofNatM M 60063)) := by
    refine M.le_trans _ _ _ (ofQM_le_of_leB M h2398) ?_
    rw [← ofQM_add M]
    exact M.le_trans _ _ _ hll60_lo_pair.1
      (ln_le_of_leM M (ofFracM_pos M (by decide) (by decide)) hl60_pos hl60_lo)
  have hll60_hi : M.ln (M.ln (ofNatM M 60063)) ≤ₘ ofFracM M 2399 1000 := by
    refine M.le_trans _ _ _
      (ln_le_of_leM M hl60_pos (ofFracM_pos M (by decide) (by decide)) hl60_hi) ?_
    refine M.le_trans _ _ _ hll60_hi_pair.2 ?_
    rw [ofQM_add M]
    exact ofQM_le_of_leB M h2399
  -- ln(4) ∈ [1386/1000, 1388/1000], ln(ln(4)) >= 326/1000
  have h2 := ln_2_bounds M
  have hln4_eq : M.ln (ofNatM M 4) = ofNatM M 2 *ₘ M.ln (ofNatM M 2) :=
    ln_nat_powM M 2 (by decide) 2
  have hl4_lo : ofFracM M 1386 1000 ≤ₘ M.ln (ofNatM M 4) := by
    refine M.le_trans _ _ _ (ofQM_le_of_leB M h1386) ?_
    rw [hln4_eq, ← ofQM_mulNat M]
    exact M.mul_le_mul_of_nonneg_left _ _ _ (M.le_of_lt _ _ (ofNatM_pos M (by decide))) h2.1
  have hl4_hi : M.ln (ofNatM M 4) ≤ₘ ofFracM M 1388 1000 := by
    rw [hln4_eq]
    refine M.le_trans _ _ _
      (M.mul_le_mul_of_nonneg_left _ _ _ (M.le_of_lt _ _ (ofNatM_pos M (by decide))) h2.2) ?_
    rw [ofQM_mulNat M]
    exact ofQM_le_of_leB M h1388
  have hl4_pos : Zₘ <ₘ M.ln (ofNatM M 4) :=
    M.lt_of_lt_of_le _ _ _ (ofFracM_pos M (by decide) (by decide)) hl4_lo
  have hll4_lo : ofFracM M 326 1000 ≤ₘ M.ln (M.ln (ofNatM M 4)) := by
    refine M.le_trans _ _ _ (ofQM_le_of_leB M h326) ?_
    exact M.le_trans _ _ _ (atanh_lo_le M 1386 1000 3 (by decide) (by decide) (by decide))
      (ln_le_of_leM M (ofFracM_pos M (by decide) (by decide)) hl4_pos hl4_lo)
  -- w(60063) < 234/1000 <= w(4)
  have hw60_lt : wM M (ofNatM M 60063) <ₘ ofFracM M 234 1000 :=
    div_lt_ofFrac M (by decide) (by decide) hl60_pos hll60_hi hl60_lo 234 1000 (by decide) (by decide)
      (by omega)
  have hw4_ge : ofFracM M 234 1000 ≤ₘ wM M (ofNatM M 4) := by
    have hmul_lhs : (ofFracM M 234 1000 *ₘ M.ln (ofNatM M 4)) ≤ₘ
        (ofFracM M 234 1000 *ₘ ofFracM M 1388 1000) :=
      M.mul_le_mul_of_nonneg_left _ _ _ (M.le_of_lt _ _ (ofFracM_pos M (by decide) (by decide))) hl4_hi
    have h1 : (ofFracM M 234 1000 *ₘ ofFracM M 1388 1000) ≤ₘ ofFracM M 326 1000 := by
      rw [ofFracM_mul M 234 1000 1388 1000 (by decide) (by decide)]
      exact ofFracM_le_of_mul_le M (by decide) (by decide) (by omega)
    have hxy := M.le_trans _ _ _ hmul_lhs (M.le_trans _ _ _ h1 hll4_lo)
    have hres := mul_le_mul_of_nonneg_rightM M (M.le_of_lt _ _ (inv_posM M hl4_pos)) hxy
    rwa [M.mul_assoc, M.mul_inv _ (ne_zero_of_posM M hl4_pos), M.mul_one] at hres
  -- 61/40 < 7 * w(60063)
  have h60_bound : ofFracM M 61 40 <ₘ (ofNatM M 7 *ₘ wM M (ofNatM M 60063)) := by
    have hw60_gt : ofFracM M 61 280 <ₘ wM M (ofNatM M 60063) :=
      ofFrac_le_div M (by decide) (by decide) hl60_pos hll60_lo hl60_hi 61 280 (by decide) (by decide)
        (by omega)
    have hmul := M.mul_lt_mul_of_pos_left (ofNatM M 7) _ _ (ofNatM_pos M (by decide)) hw60_gt
    have heq : (ofNatM M 7 *ₘ ofFracM M 61 280) = ofFracM M 61 40 := by
      have h40_ne : ofNatM M 40 ≠ Zₘ := ne_zero_of_posM M (ofNatM_pos M (by decide))
      have h7_ne : ofNatM M 7 ≠ Zₘ := ne_zero_of_posM M (ofNatM_pos M (by decide))
      have h280_ne : ofNatM M 280 ≠ Zₘ := ne_zero_of_posM M (ofNatM_pos M (by decide))
      have hinv280 : M.inv (ofNatM M 280) = M.inv (ofNatM M 7) *ₘ M.inv (ofNatM M 40) := by
        have hchk : (ofNatM M 280 *ₘ (M.inv (ofNatM M 7) *ₘ M.inv (ofNatM M 40))) = Iₘ := by
          have : 280 = 7 * 40 := by decide
          rw [this, ofNatM_mul M, M.mul_assoc (ofNatM M 7), M.mul_comm (ofNatM M 40),
              M.mul_assoc (M.inv (ofNatM M 7)), inv_mulM M h40_ne, M.mul_one, M.mul_inv _ h7_ne]
        have h := congrArg (fun z => M.inv (ofNatM M 280) *ₘ z) hchk
        rw [← M.mul_assoc, inv_mulM M h280_ne, one_mulM M, M.mul_one] at h
        exact h.symm
      dsimp [ofFracM, divM]
      rw [hinv280, M.mul_comm (ofNatM M 61), ← M.mul_assoc,
          M.mul_comm (ofNatM M 7) (M.inv (ofNatM M 7) *ₘ M.inv (ofNatM M 40)),
          M.mul_assoc (M.inv (ofNatM M 7)),
          M.mul_comm (M.inv (ofNatM M 40)) (ofNatM M 7),
          ← M.mul_assoc (M.inv (ofNatM M 7)),
          inv_mulM M h7_ne, one_mulM M, M.mul_comm]
    rwa [heq] at hmul
  -- Unimodality on [4, 60063]
  have h1_lt_4 : Iₘ <ₘ ofNatM M 4 := by
    have h1 : ofNatM M 1 = Iₘ := by simp [ofNatM, zero_addM M]
    rw [← h1]; exact ofNatM_lt_ofNatM M (by decide)
  have hmin := wM_ge_endpoint M h1_lt_4 (ofNatM_le_ofNatM M hk4) (ofNatM_le_ofNatM M hkhi)
  rcases hmin with hw4_le | hw60_le
  · have h60_le_4 : wM M (ofNatM M 60063) ≤ₘ wM M (ofNatM M 4) :=
      M.le_trans _ _ _ (M.le_of_lt _ _ hw60_lt) hw4_ge
    have hle := M.mul_le_mul_of_nonneg_left (ofNatM M 7) _ _
      (M.le_of_lt _ _ (ofNatM_pos M (by decide))) (M.le_trans _ _ _ h60_le_4 hw4_le)
    exact M.lt_of_lt_of_le _ _ _ h60_bound hle
  · have hle := M.mul_le_mul_of_nonneg_left (ofNatM M 7) _ _
      (M.le_of_lt _ _ (ofNatM_pos M (by decide))) hw60_le
    exact M.lt_of_lt_of_le _ _ _ h60_bound hle

/-- End-to-end analytic theorem for `P_4 = 210`:
    for every `k ∈ [6, 425]`, `743 / 500 = 1.486 < 5 * w(k)`. -/
theorem P4_uniform_analytic {k : Nat} (hk6 : 6 ≤ k) (hkhi : k ≤ 425) :
    ofFracM M 743 500 <ₘ (ofNatM M 5 *ₘ wM M (ofNatM M k)) := by
  have hrc := p4_rat_cert
  obtain ⟨hsub1, hsub2, h6052, h6053, h1800, h1801, h1791, h1792, h582, hw6, h5w⟩ := hrc
  -- ln(425) ∈ [6052/1000, 6053/1000]
  have hl425 := ln_pow2_sub_div M 9 512 425 3 (by decide) (by decide) (by decide) rfl
  have hl425_lo : ofFracM M 6052 1000 ≤ₘ M.ln (ofNatM M 425) := by
    refine M.le_trans _ _ _ (ofQM_le_of_leB M h6052) ?_
    rw [← ofQM_sub M _ _ hsub1]
    exact hl425.1
  have hl425_hi : M.ln (ofNatM M 425) ≤ₘ ofFracM M 6053 1000 := by
    refine M.le_trans _ _ _ hl425.2 ?_
    rw [ofQM_sub M _ _ hsub2]
    exact ofQM_le_of_leB M h6053
  -- ln(ln(425)) ∈ [1800/1000, 1801/1000]
  have hll425_lo_pair := ln_pow2_mul_div M 2 6052 4000 4 (by decide) (by decide) (by decide)
    1000 (by decide) (by decide)
  have hll425_hi_pair := ln_pow2_mul_div M 2 6053 4000 4 (by decide) (by decide) (by decide)
    1000 (by decide) (by decide)
  have hl425_pos : Zₘ <ₘ M.ln (ofNatM M 425) :=
    M.lt_of_lt_of_le _ _ _ (ofFracM_pos M (by decide) (by decide)) hl425_lo
  have hll425_lo : ofFracM M 1800 1000 ≤ₘ M.ln (M.ln (ofNatM M 425)) := by
    refine M.le_trans _ _ _ (ofQM_le_of_leB M h1800) ?_
    rw [← ofQM_add M]
    exact M.le_trans _ _ _ hll425_lo_pair.1
      (ln_le_of_leM M (ofFracM_pos M (by decide) (by decide)) hl425_pos hl425_lo)
  have hll425_hi : M.ln (M.ln (ofNatM M 425)) ≤ₘ ofFracM M 1801 1000 := by
    refine M.le_trans _ _ _
      (ln_le_of_leM M hl425_pos (ofFracM_pos M (by decide) (by decide)) hl425_hi) ?_
    refine M.le_trans _ _ _ hll425_hi_pair.2 ?_
    rw [ofQM_add M]
    exact ofQM_le_of_leB M h1801
  -- ln(6) = ln(2) + ln(3) = 2*ln(2) + ln(3/2) ∈ [1791/1000, 1792/1000], ln(ln(6)) >= 582/1000
  have h2 := ln_2_bounds M
  have h32_lo := atanh_lo_le M 3 2 4 (by decide) (by decide) (by decide)
  have h32_hi := atanh_le_hi M 3 2 4 (by decide) (by decide) (by decide)
  have hln3_eq : M.ln (ofNatM M 3) = M.ln (ofNatM M 2) +ₘ M.ln (ofFracM M 3 2) := by
    have hprod : ofNatM M 3 = ofNatM M 2 *ₘ ofFracM M 3 2 := by
      dsimp [ofFracM, divM]
      rw [M.mul_comm (ofNatM M 3), ← M.mul_assoc,
          M.mul_inv _ (ne_zero_of_posM M (ofNatM_pos M (by decide))), one_mulM M]
    rw [hprod, ln_mulM M (ofNatM_pos M (by decide)) (ofFracM_pos M (by decide) (by decide))]
  have hln6_eq : M.ln (ofNatM M 6) = M.ln (ofNatM M 2) +ₘ M.ln (ofNatM M 3) := by
    have : 6 = 2 * 3 := by decide
    rw [this, ofNatM_mul M, ln_mulM M (ofNatM_pos M (by decide)) (ofNatM_pos M (by decide))]
  have hl6_lo : ofFracM M 1791 1000 ≤ₘ M.ln (ofNatM M 6) := by
    refine M.le_trans _ _ _ (ofQM_le_of_leB M h1791) ?_
    rw [hln6_eq, hln3_eq, ← ofQM_add M, ← ofQM_add M]
    exact add_le_addM M h2.1 (add_le_addM M h2.1 h32_lo)
  have hl6_hi : M.ln (ofNatM M 6) ≤ₘ ofFracM M 1792 1000 := by
    rw [hln6_eq, hln3_eq]
    refine M.le_trans _ _ _ (add_le_addM M h2.2 (add_le_addM M h2.2 h32_hi)) ?_
    rw [ofQM_add M, ofQM_add M]
    exact ofQM_le_of_leB M h1792
  have hl6_pos : Zₘ <ₘ M.ln (ofNatM M 6) :=
    M.lt_of_lt_of_le _ _ _ (ofFracM_pos M (by decide) (by decide)) hl6_lo
  have hll6_lo : ofFracM M 582 1000 ≤ₘ M.ln (M.ln (ofNatM M 6)) := by
    refine M.le_trans _ _ _ (ofQM_le_of_leB M h582) ?_
    exact M.le_trans _ _ _ (atanh_lo_le M 1791 1000 5 (by decide) (by decide) (by decide))
      (ln_le_of_leM M (ofFracM_pos M (by decide) (by decide)) hl6_pos hl6_lo)
  -- w(425) < 582/1792 <= w(6)
  have hw425_lt : wM M (ofNatM M 425) <ₘ ofFracM M 582 1792 :=
    div_lt_ofFrac M (by decide) (by decide) hl425_pos hll425_hi hl425_lo 582 1792 (by decide) (by decide)
      (by omega)
  have hw6_ge : ofFracM M 582 1792 ≤ₘ wM M (ofNatM M 6) := by
    have hmul_lhs : (ofFracM M 582 1792 *ₘ M.ln (ofNatM M 6)) ≤ₘ
        (ofFracM M 582 1792 *ₘ ofFracM M 1792 1000) :=
      M.mul_le_mul_of_nonneg_left _ _ _ (M.le_of_lt _ _ (ofFracM_pos M (by decide) (by decide))) hl6_hi
    have hprod_eq : (ofFracM M 582 1792 *ₘ ofFracM M 1792 1000) = ofFracM M 582 1000 := by
      dsimp [ofFracM, divM]
      rw [M.mul_assoc (ofNatM M 582),
          ← M.mul_assoc (M.inv (ofNatM M 1792)) (ofNatM M 1792),
          inv_mulM M (ne_zero_of_posM M (ofNatM_pos M (by decide))), one_mulM M]
    rw [hprod_eq] at hmul_lhs
    have hxy := M.le_trans _ _ _ hmul_lhs hll6_lo
    have hres := mul_le_mul_of_nonneg_rightM M (M.le_of_lt _ _ (inv_posM M hl6_pos)) hxy
    rwa [M.mul_assoc, M.mul_inv _ (ne_zero_of_posM M hl6_pos), M.mul_one] at hres
  -- 743/500 < 5 * w(425)
  have h425_bound : ofFracM M 743 500 <ₘ (ofNatM M 5 *ₘ wM M (ofNatM M 425)) := by
    have hw425_gt : ofFracM M 743 2500 <ₘ wM M (ofNatM M 425) :=
      ofFrac_le_div M (by decide) (by decide) hl425_pos hll425_lo hl425_hi 743 2500 (by decide) (by decide)
        (by omega)
    have hmul := M.mul_lt_mul_of_pos_left (ofNatM M 5) _ _ (ofNatM_pos M (by decide)) hw425_gt
    have heq : (ofNatM M 5 *ₘ ofFracM M 743 2500) = ofFracM M 743 500 := by
      have h500_ne : ofNatM M 500 ≠ Zₘ := ne_zero_of_posM M (ofNatM_pos M (by decide))
      have h5_ne : ofNatM M 5 ≠ Zₘ := ne_zero_of_posM M (ofNatM_pos M (by decide))
      have h2500_ne : ofNatM M 2500 ≠ Zₘ := ne_zero_of_posM M (ofNatM_pos M (by decide))
      have hinv2500 : M.inv (ofNatM M 2500) = M.inv (ofNatM M 5) *ₘ M.inv (ofNatM M 500) := by
        have hchk : (ofNatM M 2500 *ₘ (M.inv (ofNatM M 5) *ₘ M.inv (ofNatM M 500))) = Iₘ := by
          have : 2500 = 5 * 500 := by decide
          rw [this, ofNatM_mul M, M.mul_assoc (ofNatM M 5), M.mul_comm (ofNatM M 500),
              M.mul_assoc (M.inv (ofNatM M 5)), inv_mulM M h500_ne, M.mul_one, M.mul_inv _ h5_ne]
        have h := congrArg (fun z => M.inv (ofNatM M 2500) *ₘ z) hchk
        rw [← M.mul_assoc, inv_mulM M h2500_ne, one_mulM M, M.mul_one] at h
        exact h.symm
      dsimp [ofFracM, divM]
      rw [hinv2500, M.mul_comm (ofNatM M 743), ← M.mul_assoc,
          M.mul_comm (ofNatM M 5) (M.inv (ofNatM M 5) *ₘ M.inv (ofNatM M 500)),
          M.mul_assoc (M.inv (ofNatM M 5)),
          M.mul_comm (M.inv (ofNatM M 500)) (ofNatM M 5),
          ← M.mul_assoc (M.inv (ofNatM M 5)),
          inv_mulM M h5_ne, one_mulM M, M.mul_comm]
    rwa [heq] at hmul
  -- Unimodality on [6, 425]
  have h1_lt_6 : Iₘ <ₘ ofNatM M 6 := by
    have h1 : ofNatM M 1 = Iₘ := by simp [ofNatM, zero_addM M]
    rw [← h1]; exact ofNatM_lt_ofNatM M (by decide)
  have hmin := wM_ge_endpoint M h1_lt_6 (ofNatM_le_ofNatM M hk6) (ofNatM_le_ofNatM M hkhi)
  rcases hmin with hw6_le | hw425_le
  · have h425_le_6 : wM M (ofNatM M 425) ≤ₘ wM M (ofNatM M 6) :=
      M.le_trans _ _ _ (M.le_of_lt _ _ hw425_lt) hw6_ge
    have hle := M.mul_le_mul_of_nonneg_left (ofNatM M 5) _ _
      (M.le_of_lt _ _ (ofNatM_pos M (by decide))) (M.le_trans _ _ _ h425_le_6 hw6_le)
    exact M.lt_of_lt_of_le _ _ _ h425_bound hle
  · have hle := M.mul_le_mul_of_nonneg_left (ofNatM M 5) _ _
      (M.le_of_lt _ _ (ofNatM_pos M (by decide))) hw425_le
    exact M.lt_of_lt_of_le _ _ _ h425_bound hle

end AnalyticCore

/-! ## Section 4: Arithmetic smooth-pair dichotomy and full combined theorems -/

def isPrimeB (p : Nat) : Bool :=
  if p < 2 then false
  else (List.range p).all (fun d =>
    if d < 2 then true else p % d != 0)

def omega (m : Nat) : Nat :=
  (List.range (m + 1)).countP (fun p => isPrimeB p && (m % p == 0))

def isSmooth (B m : Nat) : Prop :=
  0 < m ∧ ∀ p : Nat, isPrimeB p = true → p ∣ m → p ≤ B

def primes4 : List Nat := [2, 3, 5, 7]
def primes6 : List Nat := [2, 3, 5, 7, 11, 13]

private theorem countP_ge_of_nodup_subset {β : Type} [DecidableEq β]
    (pred : β → Bool) (S L : List β)
    (hnd : L.Nodup)
    (hsub : ∀ x ∈ L, x ∈ S)
    (hpred : ∀ x ∈ L, pred x = true) :
    L.length ≤ S.countP pred := by
  have h1 : ∀ (xs ys : List β), xs.Nodup → (∀ x ∈ xs, x ∈ ys) →
      (∀ x ∈ xs, pred x = true) → xs.length ≤ ys.countP pred := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _; exact Nat.zero_le _
    | cons a rest ih =>
      intro ys hnd' hsub' hpred'
      rw [List.nodup_cons] at hnd'
      obtain ⟨ha_not, hrest_nd⟩ := hnd'
      have ha_mem : a ∈ ys := hsub' a (List.mem_cons_self ..)
      have ha_p : pred a = true := hpred' a (List.mem_cons_self ..)
      have hsub_erase : ∀ x ∈ rest, x ∈ ys.erase a := by
        intro x hx
        have hx_ne : x ≠ a := fun heq => ha_not (heq ▸ hx)
        exact List.mem_erase_of_ne hx_ne |>.mpr (hsub' x (List.mem_cons_of_mem a hx))
      have hih := ih (ys.erase a) hrest_nd hsub_erase
        (fun x hx => hpred' x (List.mem_cons_of_mem a hx))
      have herase : (ys.erase a).countP pred + 1 = ys.countP pred := by
        have : ∀ zs : List β, a ∈ zs → (zs.erase a).countP pred + 1 = zs.countP pred := by
          intro zs
          induction zs with
          | nil => intro h; cases h
          | cons b bs ihb =>
            intro hmem
            by_cases hab : b = a
            · subst hab; simp [List.erase_cons_head, ha_p]
            · have hb_mem : a ∈ bs := by
                rcases List.mem_cons.mp hmem with rfl | hrest
                · exact absurd rfl hab
                · exact hrest
              have : (b :: bs).erase a = b :: bs.erase a := by simp [hab]
              rw [this, List.countP_cons, List.countP_cons]
              have := ihb hb_mem
              omega
        exact this ys ha_mem
      simp only [List.length_cons]; omega
  exact h1 L S hnd hsub hpred

private theorem omega_ge_succ_of_not_smooth (ps : List Nat) (P B q : Nat)
    (hP_pos : 0 < P) (hq_pos : 0 < q)
    (hnd : ps.Nodup)
    (hprime : ∀ p ∈ ps, isPrimeB p = true)
    (hleB : ∀ p ∈ ps, p ≤ B)
    (hdvdP : ∀ p ∈ ps, p ∣ P)
    (hns : ¬ isSmooth B q) :
    ps.length + 1 ≤ omega (q * P) := by
  have hm_pos : 0 < q * P := Nat.mul_pos hq_pos hP_pos
  have hex : ∃ r : Nat, isPrimeB r = true ∧ r ∣ q ∧ B < r := by
    by_cases h : ∃ r : Nat, isPrimeB r = true ∧ r ∣ q ∧ B < r
    · exact h
    · exfalso; apply hns
      refine ⟨hq_pos, ?_⟩
      intro r hr hdiv
      by_cases hle : r ≤ B
      · exact hle
      · exact absurd ⟨r, hr, hdiv, by omega⟩ h
  obtain ⟨r, hr_p, hr_div, hr_gt⟩ := hex
  have hr_not_in : r ∉ ps := by
    intro hmem; have := hleB r hmem; omega
  have hnd' : (r :: ps).Nodup := List.nodup_cons.mpr ⟨hr_not_in, hnd⟩
  have hdiv_all : ∀ p ∈ (r :: ps), p ∣ q * P := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact Nat.dvd_trans hr_div (Nat.dvd_mul_right q P)
    · exact Nat.dvd_trans (hdvdP p hrest) (Nat.dvd_mul_left P q)
  have hsub : ∀ p ∈ (r :: ps), p ∈ List.range (q * P + 1) := by
    intro p hp
    rw [List.mem_range]
    have hle := Nat.le_of_dvd hm_pos (hdiv_all p hp)
    omega
  have hpred : ∀ p ∈ (r :: ps), (isPrimeB p && (q * P % p == 0)) = true := by
    intro p hp
    have hp_prime : isPrimeB p = true := by
      rcases List.mem_cons.mp hp with rfl | hrest
      · exact hr_p
      · exact hprime p hrest
    have hp_mod : (q * P % p == 0) = true :=
      beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd (hdiv_all p hp))
    simp [hp_prime, hp_mod]
  exact countP_ge_of_nodup_subset _ _ _ hnd' hsub hpred

theorem p4_omega_ge_5_above_threshold (M7 : Nat)
    (hstormer : ∀ m : Nat, M7 < m → ¬ (isSmooth 7 m ∧ isSmooth 7 (m + 1)))
    (n : Nat) (hn : 210 * M7 < n) :
    ∃ k : Nat, 6 ≤ k ∧ k ≤ 425 ∧ 5 ≤ omega (n + k) := by
  let r := (n + 6) % 210
  let k0 := if r = 0 then 6 else 6 + (210 - r)
  have hk0_lo : 6 ≤ k0 := by dsimp [k0]; split <;> omega
  have hk0_hi : k0 ≤ 215 := by dsimp [k0]; have : r < 210 := Nat.mod_lt _ (by decide); split <;> omega
  have hmod0 : (n + k0) % 210 = 0 := by
    dsimp [k0, r]
    by_cases h : (n + 6) % 210 = 0
    · simp only [↓reduceIte, h]
    · simp only [h, ↓reduceIte]
      have hlt : (n + 6) % 210 < 210 := Nat.mod_lt _ (by decide)
      omega
  let m := (n + k0) / 210
  have hm_eq : n + k0 = m * 210 := by
    dsimp [m]; have := Nat.div_add_mod (n + k0) 210; rw [hmod0] at this; omega
  have hm_gt : M7 < m := by omega
  have hns_pair : ¬ (isSmooth 7 m ∧ isSmooth 7 (m + 1)) := hstormer m hm_gt
  by_cases hsm0 : isSmooth 7 m
  · have hsm1 : ¬ isSmooth 7 (m + 1) := fun h => hns_pair ⟨hsm0, h⟩
    refine ⟨k0 + 210, by omega, by omega, ?_⟩
    have hm1_eq : n + (k0 + 210) = (m + 1) * 210 := by
      have : n + (k0 + 210) = (n + k0) + 210 := by omega
      rw [this, hm_eq, Nat.add_mul, Nat.one_mul]
    rw [hm1_eq]
    have h := omega_ge_succ_of_not_smooth primes4 210 7 (m + 1)
      (by decide) (by omega) (by decide)
      (by intro p hp; simp only [primes4, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> decide)
      (by intro p hp; simp only [primes4, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> decide)
      (by intro p hp; simp only [primes4, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> decide)
      hsm1
    simpa only [primes4, List.length_cons, List.length_nil] using h
  · refine ⟨k0, hk0_lo, by omega, ?_⟩
    rw [hm_eq]
    have h := omega_ge_succ_of_not_smooth primes4 210 7 m
      (by decide) (by omega) (by decide)
      (by intro p hp; simp only [primes4, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> decide)
      (by intro p hp; simp only [primes4, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> decide)
      (by intro p hp; simp only [primes4, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> decide)
      hsm0
    simpa only [primes4, List.length_cons, List.length_nil] using h

theorem p6_omega_ge_7_above_threshold (M13 : Nat)
    (hstormer : ∀ m : Nat, M13 < m → ¬ (isSmooth 13 m ∧ isSmooth 13 (m + 1)))
    (n : Nat) (hn : 30030 * M13 < n) :
    ∃ k : Nat, 4 ≤ k ∧ k ≤ 60063 ∧ 7 ≤ omega (n + k) := by
  let r := (n + 4) % 30030
  let k0 := if r = 0 then 4 else 4 + (30030 - r)
  have hk0_lo : 4 ≤ k0 := by dsimp [k0]; split <;> omega
  have hk0_hi : k0 ≤ 30033 := by dsimp [k0]; have : r < 30030 := Nat.mod_lt _ (by decide); split <;> omega
  have hmod0 : (n + k0) % 30030 = 0 := by
    dsimp [k0, r]
    by_cases h : (n + 4) % 30030 = 0
    · simp only [↓reduceIte, h]
    · simp only [h, ↓reduceIte]
      have hlt : (n + 4) % 30030 < 30030 := Nat.mod_lt _ (by decide)
      omega
  let m := (n + k0) / 30030
  have hm_eq : n + k0 = m * 30030 := by
    dsimp [m]; have := Nat.div_add_mod (n + k0) 30030; rw [hmod0] at this; omega
  have hm_gt : M13 < m := by omega
  have hns_pair : ¬ (isSmooth 13 m ∧ isSmooth 13 (m + 1)) := hstormer m hm_gt
  by_cases hsm0 : isSmooth 13 m
  · have hsm1 : ¬ isSmooth 13 (m + 1) := fun h => hns_pair ⟨hsm0, h⟩
    refine ⟨k0 + 30030, by omega, by omega, ?_⟩
    have hm1_eq : n + (k0 + 30030) = (m + 1) * 30030 := by
      have : n + (k0 + 30030) = (n + k0) + 30030 := by omega
      rw [this, hm_eq, Nat.add_mul, Nat.one_mul]
    rw [hm1_eq]
    have h := omega_ge_succ_of_not_smooth primes6 30030 13 (m + 1)
      (by decide) (by omega) (by decide)
      (by intro p hp; simp only [primes6, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by intro p hp; simp only [primes6, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by intro p hp; simp only [primes6, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      hsm1
    simpa only [primes6, List.length_cons, List.length_nil] using h
  · refine ⟨k0, hk0_lo, by omega, ?_⟩
    rw [hm_eq]
    have h := omega_ge_succ_of_not_smooth primes6 30030 13 m
      (by decide) (by omega) (by decide)
      (by intro p hp; simp only [primes6, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by intro p hp; simp only [primes6, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by intro p hp; simp only [primes6, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      hsm0
    simpa only [primes6, List.length_cons, List.length_nil] using h

/-- End-to-end asymptotic lower bound for Erdos #1203 (`P_6 = 30030`):
    conditional only on Stormer's finiteness bound `M13` for consecutive 13-smooth pairs,
    for EVERY `n > 30030 * M13` there exists `k ∈ [4, 60063]` such that
    `61 / 40 = 1.525 < omega(n + k) * w(k)`. -/
theorem P6_liminf_bound_full {α : Type} (M : LogExpModel α) (M13 : Nat)
    (hstormer : ∀ m : Nat, M13 < m → ¬ (isSmooth 13 m ∧ isSmooth 13 (m + 1)))
    (n : Nat) (hn : 30030 * M13 < n) :
    ∃ k : Nat, 4 ≤ k ∧ k ≤ 60063 ∧ 7 ≤ omega (n + k) ∧
      M.lt (ofFracM M 61 40) (M.mul (ofNatM M (omega (n + k))) (wM M (ofNatM M k))) := by
  obtain ⟨k, hk4, hkhi, homega⟩ := p6_omega_ge_7_above_threshold M13 hstormer n hn
  refine ⟨k, hk4, hkhi, homega, ?_⟩
  have h1 := P6_uniform_analytic M hk4 hkhi
  have hw_pos : M.lt M.zero (wM M (ofNatM M k)) := by
    have hlt := M.lt_trans _ _ _ (ofFracM_pos M (by decide) (by decide)) h1
    rcases M.le_total M.zero (wM M (ofNatM M k)) with hle | hge
    · rcases M.lt_or_eq_of_le _ _ hle with hpos | heq
      · exact hpos
      · rw [← heq, mul_zeroM M] at hlt
        exact False.elim (M.lt_irrefl _ hlt)
    · have hm := M.mul_le_mul_of_nonneg_left (ofNatM M 7) _ _
        (M.le_of_lt _ _ (ofNatM_pos M (by decide))) hge
      rw [mul_zeroM M] at hm
      exact False.elim (M.lt_irrefl _ (M.lt_of_lt_of_le _ _ _ hlt hm))
  have h7_le : M.le (ofNatM M 7) (ofNatM M (omega (n + k))) := ofNatM_le_ofNatM M homega
  exact M.lt_of_lt_of_le _ _ _ h1
    (mul_le_mul_of_nonneg_rightM M (M.le_of_lt _ _ hw_pos) h7_le)

/-- End-to-end asymptotic lower bound for Erdos #1203 (`P_4 = 210`):
    conditional only on Stormer's finiteness bound `M7` (classically `4374`, giving
    `n > 918,540`), for EVERY `n > 210 * M7` there exists `k ∈ [6, 425]` such that
    `743 / 500 = 1.486 < omega(n + k) * w(k)`. -/
theorem P4_bound_full {α : Type} (M : LogExpModel α) (M7 : Nat)
    (hstormer : ∀ m : Nat, M7 < m → ¬ (isSmooth 7 m ∧ isSmooth 7 (m + 1)))
    (n : Nat) (hn : 210 * M7 < n) :
    ∃ k : Nat, 6 ≤ k ∧ k ≤ 425 ∧ 5 ≤ omega (n + k) ∧
      M.lt (ofFracM M 743 500) (M.mul (ofNatM M (omega (n + k))) (wM M (ofNatM M k))) := by
  obtain ⟨k, hk6, hkhi, homega⟩ := p4_omega_ge_5_above_threshold M7 hstormer n hn
  refine ⟨k, hk6, hkhi, homega, ?_⟩
  have h1 := P4_uniform_analytic M hk6 hkhi
  have hw_pos : M.lt M.zero (wM M (ofNatM M k)) := by
    have hlt := M.lt_trans _ _ _ (ofFracM_pos M (by decide) (by decide)) h1
    rcases M.le_total M.zero (wM M (ofNatM M k)) with hle | hge
    · rcases M.lt_or_eq_of_le _ _ hle with hpos | heq
      · exact hpos
      · rw [← heq, mul_zeroM M] at hlt
        exact False.elim (M.lt_irrefl _ hlt)
    · have hm := M.mul_le_mul_of_nonneg_left (ofNatM M 5) _ _
        (M.le_of_lt _ _ (ofNatM_pos M (by decide))) hge
      rw [mul_zeroM M] at hm
      exact False.elim (M.lt_irrefl _ (M.lt_of_lt_of_le _ _ _ hlt hm))
  have h5_le : M.le (ofNatM M 5) (ofNatM M (omega (n + k))) := ofNatM_le_ofNatM M homega
  exact M.lt_of_lt_of_le _ _ _ h1
    (mul_le_mul_of_nonneg_rightM M (M.le_of_lt _ _ hw_pos) h5_le)

/-- Exact zero-axiom percentage improvement and explicit `P_4` threshold check. -/
theorem P6_beats_P9_by_over_10_pct :
    138401 * 110 < 152500 * 100 ∧ (4374 * 210 = 918540) := by
  decide

end Erdos1203LiminfFull
