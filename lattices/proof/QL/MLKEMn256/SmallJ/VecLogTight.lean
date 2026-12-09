/-
Copyright (c) 2026. All rights reserved.
-/
import QL.MLKEMn256.SmallJ.DepthBoundaries

/-!
# Per-Variable Log-Exponent Summary Bounds (`VecLogPolLe` & `VecSubstLe`) for `QL.Pol`

Refines `LogPolLe` / `LogSubstLe` by tracking per-coordinate degree bounds `degs : List (Option ℕ)`
(non-last positions of monomials) and `tails : List (Option ℕ)` (last positions of monomials),
where `none` certifies exact exponent `0` (variable absent) and `some d` certifies `p.deg ≤ 2 ^ d`.

Key properties:
1. Absent coordinates (`none`) are completely skipped by `Pol.substMon`, eliminating cross-variable
   pollution across `Ctx.Bounds.toOver`, `PBd.of_ext`, and `Ctx.Unary.ext`.
2. Sharp power degree rule: `e.lin * 2 ^ k + e.log ≤ 2 ^ (ed + k)` (zero `+ 1` slop).
3. Linear-time `O(w)` merge caps (`vAddCap`, `vMaxCap`, `vMulCap`, `vPowerCap`, `vSubstCap`)
   with O(1) fast paths when `tails = []`.
4. Seamless two-way bridge (`toLogPolLe` and `of_logPolLe`) with `LogPolLe`.
-/

namespace QL.MLKEMn256

open QL QL.Power QL.Monomial

/-! ## 1. Per-Coordinate `Option ℕ` Arithmetic & Lemmas -/

/-- `optPowLe p o`: `none` means exact `p = 0`; `some d` means `p.deg ≤ 2 ^ d`. -/
def optPowLe (p : Power) : Option ℕ → Prop
  | none => p = 0
  | some d => p.deg ≤ 2 ^ d

def optMax : Option ℕ → Option ℕ → Option ℕ
  | none, b => b
  | a, none => a
  | some a, some b => some (fastMax a b)

/-- Log-sum of two optional degree exponents: `0 + x = x`, `2^a + 2^b ≤ 2^(max a b + 1)`. -/
def optLogAdd : Option ℕ → Option ℕ → Option ℕ
  | none, b => b
  | a, none => a
  | some a, some b => some (Nat.add (fastMax a b) 1)

/-- Scale an optional exponent by `2 ^ ed`: `0` stays `0`, `some k` becomes `some (ed + k)`. -/
def optScale (ed : ℕ) : Option ℕ → Option ℕ
  | none => none
  | some k => some (Nat.add ed k)

/-- Clamp an optional exponent to `0` (`deg ≤ 1`), preserving `none` (`0`). -/
def optClamp0 : Option ℕ → Option ℕ
  | none => none
  | some _ => some 0

def optVal : Option ℕ → ℕ
  | none => 0
  | some d => d

def optLe : Option ℕ → Option ℕ → Prop
  | none, _ => True
  | some _, none => False
  | some a, some b => a ≤ b

def optBle : Option ℕ → Option ℕ → Bool
  | none, _ => true
  | some _, none => false
  | some a, some b => Nat.ble a b

theorem optLe_of_ble {a b : Option ℕ} (h : optBle a b = true) : optLe a b := by
  cases a <;> cases b <;> simp [optBle, optLe] at h ⊢
  exact h

theorem optLe_refl (a : Option ℕ) : optLe a a := by
  cases a <;> simp [optLe]

theorem optLe_trans {a b c : Option ℕ} (h1 : optLe a b) (h2 : optLe b c) : optLe a c := by
  cases a <;> cases b <;> cases c <;> simp [optLe] at h1 h2 ⊢
  omega

theorem optLe_optMax_left (a b : Option ℕ) : optLe a (optMax a b) := by
  cases a <;> cases b <;> simp [optMax, optLe, fastMax_eq_max]

theorem optLe_optMax_right (a b : Option ℕ) : optLe b (optMax a b) := by
  cases a <;> cases b <;> simp [optMax, optLe, fastMax_eq_max]

theorem optMax_le {a b c : Option ℕ} (ha : optLe a c) (hb : optLe b c) : optLe (optMax a b) c := by
  cases a <;> cases b <;> cases c <;> simp [optMax, optLe, fastMax_eq_max] at ha hb ⊢ <;> omega

theorem optMax_self (a : Option ℕ) : optMax a a = a := by
  cases a with
  | none => rfl
  | some x => simp [optMax, fastMax_eq_max]

theorem optMax_mono {a b c d : Option ℕ} (h1 : optLe a c) (h2 : optLe b d) :
    optLe (optMax a b) (optMax c d) :=
  optMax_le (optLe_trans h1 (optLe_optMax_left _ _)) (optLe_trans h2 (optLe_optMax_right _ _))

theorem optLe_optLogAdd_left (a b : Option ℕ) : optLe a (optLogAdd a b) := by
  cases a <;> cases b <;> simp [optLogAdd, optLe, fastMax_eq_max, Nat.add_eq]
  omega

theorem optLe_optLogAdd_right (a b : Option ℕ) : optLe b (optLogAdd a b) := by
  cases a <;> cases b <;> simp [optLogAdd, optLe, fastMax_eq_max, Nat.add_eq]
  omega

theorem optLogAdd_mono {a b c d : Option ℕ} (h1 : optLe a c) (h2 : optLe b d) :
    optLe (optLogAdd a b) (optLogAdd c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [optLogAdd, optLe, fastMax_eq_max, Nat.add_eq] at h1 h2 ⊢ <;> omega

theorem optVal_mono {a b : Option ℕ} (h : optLe a b) : optVal a ≤ optVal b := by
  cases a <;> cases b <;> simp [optLe, optVal] at h ⊢
  exact h

theorem optVal_optMax (a b : Option ℕ) : optVal (optMax a b) = Max.max (optVal a) (optVal b) := by
  cases a <;> cases b <;> simp [optMax, optVal, fastMax_eq_max]

theorem power_zero_deg_eq : (0 : Power).deg = 0 := rfl

theorem optPowLe_zero (o : Option ℕ) : optPowLe (0 : Power) o := by
  cases o with
  | none => rfl
  | some d => change (0 : Power).deg ≤ 2 ^ d; exact Nat.zero_le _

theorem optPowLe_mono {p : Power} {a b : Option ℕ} (hp : optPowLe p a) (hab : optLe a b) :
    optPowLe p b := by
  cases a with
  | none => subst hp; exact optPowLe_zero b
  | some x =>
    cases b with
    | none => exact False.elim hab
    | some y => exact le_trans hp (Nat.pow_le_pow_right (by omega) hab)

theorem optPowLe_deg_le {p : Power} {o : Option ℕ} (hp : optPowLe p o) :
    p.deg ≤ 2 ^ optVal o := by
  cases o with
  | none => subst hp; change (0 : Power).deg ≤ 1; decide
  | some d => exact hp

theorem power_max_zero_left (q : Power) : Max.max (0 : Power) q = q := by
  cases q with | mk l g =>
    change Power.mk (Max.max 0 l) (Max.max (0 + 0) (l + g) - Max.max 0 l) = Power.mk l g
    simp

theorem power_max_zero_right (p : Power) : Max.max p (0 : Power) = p := by
  cases p with | mk l g =>
    change Power.mk (Max.max l 0) (Max.max (l + g) (0 + 0) - Max.max l 0) = Power.mk l g
    simp

theorem optPowLe_max {p q : Power} {a b : Option ℕ} (hp : optPowLe p a) (hq : optPowLe q b) :
    optPowLe (Max.max p q) (optMax a b) := by
  cases a with
  | none => subst hp; rw [power_max_zero_left]; exact hq
  | some x =>
    cases b with
    | none => subst hq; rw [power_max_zero_right]; exact hp
    | some y =>
      show (Max.max p q).deg ≤ 2 ^ fastMax x y
      rw [fastMax_eq_max]
      refine le_trans (power_deg_max_le p q) (max_le ?_ ?_)
      · exact le_trans hp (Nat.pow_le_pow_right (by omega) (le_max_left x y))
      · exact le_trans hq (Nat.pow_le_pow_right (by omega) (le_max_right x y))

theorem power_add_zero_left (q : Power) : (0 : Power) + q = q := by
  cases q with | mk l g => change Power.mk (0 + l) (0 + g) = Power.mk l g; simp

theorem power_add_zero_right (p : Power) : p + (0 : Power) = p := by
  cases p with | mk l g => change Power.mk (l + 0) (g + 0) = Power.mk l g; simp

theorem power_deg_add (p q : Power) : (p + q).deg = p.deg + q.deg := by
  cases p; cases q; unfold Power.deg; change (_ + _) + (_ + _) = _ + _ + (_ + _); omega

theorem optPowLe_add {p q : Power} {a b : Option ℕ} (hp : optPowLe p a) (hq : optPowLe q b) :
    optPowLe (p + q) (optLogAdd a b) := by
  cases a with
  | none => subst hp; rw [power_add_zero_left]; exact hq
  | some x =>
    cases b with
    | none => subst hq; rw [power_add_zero_right]; exact hp
    | some y =>
      show (p + q).deg ≤ 2 ^ Nat.add (fastMax x y) 1
      rw [power_deg_add]
      exact le_trans (Nat.add_le_add hp hq) (two_pow_add_two_pow_le_fast x y)

/-- Sharp power scaling: `e.lin * 2^k + e.log ≤ 2^(ed + k)` with ZERO `+ 1` slop! -/
theorem optPowLe_scale {z e : Power} {o : Option ℕ} {ed : ℕ}
    (hz : optPowLe z o) (he : e.deg ≤ 2 ^ ed) :
    optPowLe (if z.deg = 0 then 0 else z.times e.lin + ⟨0, e.log⟩) (optScale ed o) := by
  cases o with
  | none =>
    subst hz; simp [optScale, optPowLe]
  | some k =>
    split
    · exact optPowLe_zero _
    · show (z.times e.lin + ⟨0, e.log⟩).deg ≤ 2 ^ Nat.add ed k
      have hadd : (z.times e.lin + ⟨0, e.log⟩).deg = z.deg * e.lin + e.log := by
        unfold Power.times Power.deg
        change (z.lin * e.lin + 0) + (z.log * e.lin + e.log) = (z.lin + z.log) * e.lin + e.log
        ring
      rw [hadd]
      have hlin : z.deg * e.lin ≤ 2 ^ k * e.lin := Nat.mul_le_mul_right e.lin hz
      have hlog : e.log ≤ 2 ^ k * e.log := Nat.le_mul_of_pos_left e.log (Nat.two_pow_pos k)
      have hsum : 2 ^ k * e.lin + 2 ^ k * e.log = 2 ^ k * e.deg := by
        unfold Power.deg; ring
      have hmul : 2 ^ k * e.deg ≤ 2 ^ k * 2 ^ ed := Nat.mul_le_mul_left _ he
      have hpow : 2 ^ k * 2 ^ ed = 2 ^ Nat.add ed k := by
        rw [← pow_add, Nat.add_comm]; rfl
      omega

theorem optPowLe_digits_times {z : Power} {o : Option ℕ} {k ed : ℕ}
    (hz : optPowLe z o) (hpos : z.deg ≠ 0) (hk : k ≤ 2 ^ ed) :
    optPowLe (Power.digits.times k) (optScale ed o) := by
  cases o with
  | none => subst hz; exact absurd power_zero_deg_eq hpos
  | some d =>
    show (Power.digits.times k).deg ≤ 2 ^ Nat.add ed d
    have hdeg : (Power.digits.times k).deg = k := by
      unfold Power.digits Power.times Power.deg; simp
    rw [hdeg]
    exact le_trans hk (Nat.pow_le_pow_right (by omega) (Nat.le_add_right ed d))

theorem optPowLe_digits_clamp {z : Power} {o : Option ℕ} (hz : optPowLe z o) (hpos : z.deg ≠ 0) :
    optPowLe Power.digits (optClamp0 o) := by
  cases o with
  | none => subst hz; exact absurd power_zero_deg_eq hpos
  | some _ => show Power.digits.deg ≤ 2 ^ 0; decide

/-! ## 2. Per-Variable List Operations & Tail-Closure -/

def listOptMax : List (Option ℕ) → Option ℕ
  | [] => none
  | x :: r => optMax x (listOptMax r)

def listOptLe : List (Option ℕ) → List (Option ℕ) → Prop
  | [], _ => True
  | x :: r, [] => x = none ∧ listOptLe r []
  | x :: r, y :: s => optLe x y ∧ listOptLe r s

def listOptBle : List (Option ℕ) → List (Option ℕ) → Bool
  | [], _ => true
  | x :: r, [] => x.isNone && listOptBle r []
  | x :: r, y :: s => optBle x y && listOptBle r s

theorem listOptLe_of_ble : ∀ {a b : List (Option ℕ)}, listOptBle a b = true → listOptLe a b
  | [], _, _ => trivial
  | x :: r, [], h => by
    simp only [listOptBle, Bool.and_eq_true] at h
    cases x with
    | none => exact ⟨rfl, listOptLe_of_ble h.2⟩
    | some _ => simp at h
  | x :: r, y :: s, h => by
    simp only [listOptBle, Bool.and_eq_true] at h
    exact ⟨optLe_of_ble h.1, listOptLe_of_ble h.2⟩

theorem listOptLe_refl : ∀ l : List (Option ℕ), listOptLe l l
  | [] => trivial
  | x :: r => ⟨optLe_refl x, listOptLe_refl r⟩

theorem listOptLe_trans : ∀ {a b c : List (Option ℕ)}, listOptLe a b → listOptLe b c → listOptLe a c
  | [], _, _, _, _ => trivial
  | x :: r, [], [], h1, _ => h1
  | x :: r, [], y :: s, h1, _ => ⟨by rw [h1.1]; trivial, listOptLe_trans h1.2 trivial⟩
  | x :: r, y :: s, [], h1, h2 =>
    ⟨by rw [h2.1] at h1; cases x with | none => rfl | some _ => exact False.elim h1.1,
     listOptLe_trans h1.2 h2.2⟩
  | x :: r, y :: s, z :: t, h1, h2 => ⟨optLe_trans h1.1 h2.1, listOptLe_trans h1.2 h2.2⟩

theorem listOptLe_headD {a b : List (Option ℕ)} (h : listOptLe a b) :
    optLe (a.headD none) (b.headD none) := by
  cases a with
  | nil => trivial
  | cons x r =>
    cases b with
    | nil => rw [h.1]; trivial
    | cons y s => exact h.1

theorem listOptLe_tail {a b : List (Option ℕ)} (h : listOptLe a b) :
    listOptLe a.tail b.tail := by
  cases a with
  | nil => trivial
  | cons x r =>
    cases b with
    | nil => exact h.2
    | cons y s => exact h.2

/-- Trim trailing `none`s to keep `List (Option ℕ)` compact. -/
def trimOpt : List (Option ℕ) → List (Option ℕ)
  | [] => []
  | x :: r =>
    match trimOpt r with
    | [] => match x with | none => [] | some d => [some d]
    | t => x :: t

theorem listOptLe_trimOpt : ∀ l : List (Option ℕ), listOptLe l (trimOpt l)
  | [] => trivial
  | x :: r => by
    have ih := listOptLe_trimOpt r
    unfold trimOpt
    cases htr : trimOpt r with
    | nil =>
      rw [htr] at ih
      cases x with
      | none => exact ⟨rfl, ih⟩
      | some d => exact ⟨le_refl d, ih⟩
    | cons a s =>
      rw [htr] at ih
      exact ⟨optLe_refl x, ih⟩

theorem listOptLe_trimOpt_rev : ∀ l : List (Option ℕ), listOptLe (trimOpt l) l
  | [] => trivial
  | x :: r => by
    have ih := listOptLe_trimOpt_rev r
    unfold trimOpt
    cases htr : trimOpt r with
    | nil =>
      rw [htr] at ih
      cases x with
      | none => trivial
      | some d => exact ⟨le_refl d, trivial⟩
    | cons a s =>
      rw [htr] at ih
      exact ⟨optLe_refl x, ih⟩

/-- Pointwise `optMax` of two optional exponent lists. -/
def listOptZipMax : List (Option ℕ) → List (Option ℕ) → List (Option ℕ)
  | [], b => b
  | a, [] => a
  | x :: r, y :: s => optMax x y :: listOptZipMax r s

theorem listOptLe_zipMax_left : ∀ a b : List (Option ℕ), listOptLe a (listOptZipMax a b)
  | [], _ => trivial
  | _ :: _, [] => listOptLe_refl _
  | x :: r, y :: s => ⟨optLe_optMax_left x y, listOptLe_zipMax_left r s⟩

theorem listOptLe_zipMax_right : ∀ a b : List (Option ℕ), listOptLe b (listOptZipMax a b)
  | [], _ => listOptLe_refl _
  | _ :: _, [] => trivial
  | x :: r, y :: s => ⟨optLe_optMax_right x y, listOptLe_zipMax_right r s⟩

/-- Pointwise `optLogAdd` of two optional exponent lists (for tail-free multiplication). -/
def listOptZipAdd : List (Option ℕ) → List (Option ℕ) → List (Option ℕ)
  | [], b => b
  | a, [] => a
  | x :: r, y :: s => optLogAdd x y :: listOptZipAdd r s

theorem listOptZipAdd_headD (a b : List (Option ℕ)) :
    (listOptZipAdd a b).headD none = optLogAdd (a.headD none) (b.headD none) := by
  cases a with
  | nil => cases b <;> rfl
  | cons x r => cases b with
    | nil => cases x <;> rfl
    | cons y s => rfl

theorem listOptZipAdd_tail (a b : List (Option ℕ)) :
    (listOptZipAdd a b).tail = listOptZipAdd a.tail b.tail := by
  cases a with
  | nil => cases b <;> rfl
  | cons x r => cases b with
    | nil => cases r <;> rfl
    | cons y s => rfl

/-- Tail-closure up to width `w`: every nonzero tail at index `j < w` is propagated to
all `degs[i]` and `tails[i]` for `j ≤ i < w`. -/
def TailClosed : ℕ → Option ℕ → List (Option ℕ) → List (Option ℕ) → Prop
  | 0, _, _, _ => True
  | w' + 1, pref, degs, tails =>
    let p' := optMax pref (tails.headD none)
    optLe p' (degs.headD none) ∧ optLe p' (tails.headD none) ∧
    TailClosed w' p' degs.tail tails.tail

theorem tailClosed_nil_tails : ∀ (w : ℕ) (degs : List (Option ℕ)), TailClosed w none degs []
  | 0, _ => trivial
  | w' + 1, degs => ⟨trivial, trivial, tailClosed_nil_tails w' degs.tail⟩

/-- O(w) tail-closure pass. -/
def vCloseGo : ℕ → Option ℕ → List (Option ℕ) → List (Option ℕ) → List (Option ℕ) × List (Option ℕ)
  | 0, _, _, _ => ([], [])
  | w' + 1, pref, degs, tails =>
    let p' := optMax pref (tails.headD none)
    let (dr, tr) := vCloseGo w' p' degs.tail tails.tail
    (optMax (degs.headD none) p' :: dr, p' :: tr)

/-- Fast-path tail-closure: returns `(degs, [])` directly when `tails = []`! -/
def vCloseTails (w : ℕ) (degs tails : List (Option ℕ)) : List (Option ℕ) × List (Option ℕ) :=
  match tails with
  | [] => (degs, [])
  | _ => vCloseGo w none degs tails

theorem vCloseGo_tailClosed : ∀ (w : ℕ) (pref : Option ℕ) (degs tails : List (Option ℕ)),
    TailClosed w pref (vCloseGo w pref degs tails).1 (vCloseGo w pref degs tails).2
  | 0, _, _, _ => trivial
  | w' + 1, pref, degs, tails => by
    unfold vCloseGo TailClosed
    dsimp only [List.headD_cons, List.tail_cons]
    have hmax : optMax pref (optMax pref (tails.headD none)) = optMax pref (tails.headD none) := by
      cases pref <;> cases tails.headD none <;> simp [optMax, fastMax_eq_max]
    rw [hmax]
    exact ⟨optLe_optMax_right _ _, optLe_refl _, vCloseGo_tailClosed w' _ degs.tail tails.tail⟩

theorem vCloseGo_le_degs : ∀ (w : ℕ) (pref : Option ℕ) (degs tails : List (Option ℕ)),
    listOptLe (degs.take w) (vCloseGo w pref degs tails).1
  | 0, _, _, _ => by simp [listOptLe]
  | w' + 1, pref, [], tails => by simp [listOptLe]
  | w' + 1, pref, d :: dr, tails => by
    simp only [List.take_succ_cons, vCloseGo, listOptLe, List.headD_cons, List.tail_cons]
    exact ⟨optLe_optMax_left _ _, vCloseGo_le_degs w' _ dr tails.tail⟩

theorem vCloseGo_le_tails : ∀ (w : ℕ) (pref : Option ℕ) (degs tails : List (Option ℕ)),
    listOptLe (tails.take w) (vCloseGo w pref degs tails).2
  | 0, _, _, _ => by simp [listOptLe]
  | w' + 1, pref, degs, [] => by simp [listOptLe]
  | w' + 1, pref, degs, t :: tr => by
    simp only [List.take_succ_cons, vCloseGo, listOptLe, List.headD_cons, List.tail_cons]
    exact ⟨optLe_optMax_right _ _, vCloseGo_le_tails w' _ degs.tail tr⟩

theorem vCloseTails_tailClosed (w : ℕ) (degs tails : List (Option ℕ)) :
    TailClosed w none (vCloseTails w degs tails).1 (vCloseTails w degs tails).2 := by
  unfold vCloseTails
  cases tails with
  | nil => exact tailClosed_nil_tails w degs
  | cons _ _ => exact vCloseGo_tailClosed w none degs _

/-! ## 3. `VecMonoShape` & `VecMonoLe` -/

/-- Structural per-coordinate bound on a `Monomial`:
- `[]` is always valid;
- `[p]` uses `tails.headD none`;
- `p :: q :: r` uses `degs.headD none` for `p` and recurses on `q :: r` with `.tail`. -/
def VecMonoShape : Monomial → List (Option ℕ) → List (Option ℕ) → Prop
  | [], _, _ => True
  | [p], _, tails => optPowLe p (tails.headD none)
  | p :: q :: r, degs, tails =>
      optPowLe p (degs.headD none) ∧ VecMonoShape (q :: r) degs.tail tails.tail

/-- Full per-variable monomial bound: length `≤ w` AND per-coordinate `VecMonoShape`. -/
def VecMonoLe (a : Monomial) (w : ℕ) (degs tails : List (Option ℕ)) : Prop :=
  a.length ≤ w ∧ VecMonoShape a degs tails

theorem VecMonoShape.mono : ∀ {a : Monomial} {d1 d2 t1 t2 : List (Option ℕ)},
    VecMonoShape a d1 t1 → listOptLe d1 d2 → listOptLe t1 t2 → VecMonoShape a d2 t2
  | [], _, _, _, _, _, _, _ => trivial
  | [_], _, _, _, _, h, _, ht => optPowLe_mono h (listOptLe_headD ht)
  | _ :: _ :: _, _, _, _, _, h, hd, ht =>
      ⟨optPowLe_mono h.1 (listOptLe_headD hd),
       VecMonoShape.mono h.2 (listOptLe_tail hd) (listOptLe_tail ht)⟩

theorem VecMonoShape.of_take : ∀ {a : Monomial} {w : ℕ} {degs tails : List (Option ℕ)},
    a.length ≤ w → VecMonoShape a degs tails → VecMonoShape a (degs.take w) (tails.take w)
  | [], _, _, _, _, _ => trivial
  | [p], w, degs, tails, hlen, h => by
    cases w with
    | zero => simp at hlen
    | succ w' =>
      cases tails with
      | nil => exact h
      | cons t tr => exact h
  | p :: q :: r, w, degs, tails, hlen, h => by
    cases w with
    | zero => simp at hlen
    | succ w' =>
      have hlen' : (q :: r).length ≤ w' := by simp at hlen ⊢; omega
      have h1 : optPowLe p ((degs.take (w' + 1)).headD none) := by
        cases degs with | nil => exact h.1 | cons _ _ => exact h.1
      have h2 : VecMonoShape (q :: r) (degs.take (w' + 1)).tail (tails.take (w' + 1)).tail := by
        have hdt : (degs.take (w' + 1)).tail = degs.tail.take w' := by
          cases degs <;> simp
        have htt : (tails.take (w' + 1)).tail = tails.tail.take w' := by
          cases tails <;> simp
        rw [hdt, htt]
        exact VecMonoShape.of_take hlen' h.2
      exact ⟨h1, h2⟩

theorem VecMonoLe.mono {a : Monomial} {w1 w2 : ℕ} {d1 d2 t1 t2 : List (Option ℕ)}
    (h : VecMonoLe a w1 d1 t1) (hw : w1 ≤ w2) (hd : listOptLe d1 d2) (ht : listOptLe t1 t2) :
    VecMonoLe a w2 d2 t2 :=
  ⟨le_trans h.1 hw, h.2.mono hd ht⟩

theorem VecMonoLe.closeTails {a : Monomial} {w : ℕ} {degs tails : List (Option ℕ)}
    (h : VecMonoLe a w degs tails) :
    VecMonoLe a w (vCloseTails w degs tails).1 (vCloseTails w degs tails).2 := by
  refine ⟨h.1, ?_⟩
  unfold vCloseTails
  cases tails with
  | nil => exact h.2
  | cons t tr =>
    exact (VecMonoShape.of_take h.1 h.2).mono (vCloseGo_le_degs w none degs (t :: tr))
      (vCloseGo_le_tails w none degs (t :: tr))

theorem vecMonoShape_headD_le : ∀ {a : Monomial} {degs tails : List (Option ℕ)},
    VecMonoShape a degs tails →
    (a.headD 0).deg ≤ 2 ^ optVal (optMax (degs.headD none) (tails.headD none))
  | [], _, _, _ => by simp
  | [p], _, tails, h =>
    optPowLe_deg_le (optPowLe_mono h (optLe_optMax_right _ _))
  | p :: _ :: _, degs, _, h =>
    optPowLe_deg_le (optPowLe_mono h.1 (optLe_optMax_left _ _))

theorem vecMonoShape_all_le : ∀ {a : Monomial} {degs tails : List (Option ℕ)},
    VecMonoShape a degs tails →
    ∀ e ∈ a, e.deg ≤ 2 ^ optVal (optMax (listOptMax degs) (listOptMax tails))
  | [], _, _, _, _, he => by cases he
  | [p], degs, tails, h, e, he => by
    simp only [List.mem_singleton] at he; subst he
    have hlt : optLe (tails.headD none) (listOptMax tails) := by
      cases tails with | nil => trivial | cons t tr => exact optLe_optMax_left t _
    exact optPowLe_deg_le (optPowLe_mono h (optLe_trans hlt (optLe_optMax_right _ _)))
  | p :: q :: r, degs, tails, h, e, he => by
    rcases List.mem_cons.mp he with rfl | her
    · have hld : optLe (degs.headD none) (listOptMax degs) := by
        cases degs with | nil => trivial | cons d dr => exact optLe_optMax_left d _
      exact optPowLe_deg_le (optPowLe_mono h.1 (optLe_trans hld (optLe_optMax_left _ _)))
    · have ih := vecMonoShape_all_le h.2 e her
      have hdt : optLe (listOptMax degs.tail) (listOptMax degs) := by
        cases degs with | nil => trivial | cons d dr => exact optLe_optMax_right d _
      have htt : optLe (listOptMax tails.tail) (listOptMax tails) := by
        cases tails with | nil => trivial | cons t tr => exact optLe_optMax_right t _
      exact le_trans ih (Nat.pow_le_pow_right (by omega) (optVal_mono (optMax_mono hdt htt)))

theorem VecMonoLe.toMonoLe {a : Monomial} {w : ℕ} {degs tails : List (Option ℕ)}
    (h : VecMonoLe a w degs tails) :
    MonoLe a w (2 ^ optVal (optMax (listOptMax degs) (listOptMax tails))) :=
  ⟨h.1, vecMonoShape_all_le h.2⟩

theorem vecMonoShape_of_monoLe : ∀ {a : Monomial} {w ed : ℕ},
    MonoLe a w (2 ^ ed) →
    VecMonoShape a (List.replicate w (some ed)) (List.replicate w (some ed))
  | [], _, _, _ => trivial
  | [p], w, ed, h => by
    cases w with
    | zero => have := h.1; simp at this
    | succ w' => exact h.2 p (List.mem_cons_self ..)
  | p :: q :: r, w, ed, h => by
    cases w with
    | zero => have := h.1; simp at this
    | succ w' =>
      refine ⟨h.2 p (List.mem_cons_self ..), ?_⟩
      simp only [List.replicate_succ, List.tail_cons]
      exact vecMonoShape_of_monoLe
        ⟨by have := h.1; simp at this ⊢; omega, fun e he => h.2 e (List.mem_cons_of_mem p he)⟩

/-! ### `Monomial.join max` Under `TailClosed` -/

private theorem vecMonoShape_map_max :
    ∀ {b : Monomial} {w : ℕ} {s : Power} {pref : Option ℕ} {degs tails : List (Option ℕ)},
      b.length ≤ w → VecMonoShape b degs tails → optPowLe s pref → TailClosed w pref degs tails →
      VecMonoShape (b.map (Max.max s)) degs tails
  | [], _, _, _, _, _, _, _, _, _ => trivial
  | [c], w, s, pref, degs, tails, hlen, hb, hs, htc => by
    cases w with
    | zero => simp at hlen
    | succ w' =>
      simp only [List.map_cons, List.map_nil, VecMonoShape]
      have h1 := optPowLe_max hs hb
      exact optPowLe_mono h1 htc.2.1
  | c :: d :: r, w, s, pref, degs, tails, hlen, hb, hs, htc => by
    cases w with
    | zero => simp at hlen
    | succ w' =>
      simp only [List.map_cons, VecMonoShape]
      have hlen' : (d :: r).length ≤ w' := by simp at hlen ⊢; omega
      have hhead : optPowLe (Max.max s c) (degs.headD none) := by
        have hs' : optPowLe s (degs.headD none) :=
          optPowLe_mono hs (optLe_trans (optLe_optMax_left _ _) htc.1)
        have hm := optPowLe_max hs' hb.1
        rwa [optMax_self] at hm
      have hsNext : optPowLe s (optMax pref (tails.headD none)) :=
        optPowLe_mono hs (optLe_optMax_left _ _)
      exact ⟨hhead, vecMonoShape_map_max hlen' hb.2 hsNext htc.2.2⟩

theorem vecMonoLe_join_max :
    ∀ {a b : Monomial} {w : ℕ} {pref : Option ℕ} {degs tails : List (Option ℕ)},
      VecMonoLe a w degs tails → VecMonoLe b w degs tails → TailClosed w pref degs tails →
      VecMonoLe (join Max.max a b) w degs tails
  | [], b, _, _, _, _, _, hb, _ => hb
  | a :: ar, [], _, _, _, _, ha, _, _ => ha
  | [s], c :: cr, w, pref, degs, tails, ha, hb, htc => by
    cases w with
    | zero => have := hb.1; simp at this
    | succ w' =>
      have hs : optPowLe s (optMax pref (tails.headD none)) :=
        optPowLe_mono ha.2 (optLe_optMax_right _ _)
      have htc' : TailClosed (w' + 1) (optMax pref (tails.headD none)) degs tails := by
        unfold TailClosed at htc ⊢
        have hidem : optMax (optMax pref (tails.headD none)) (tails.headD none) =
            optMax pref (tails.headD none) := by
          cases pref <;> cases tails.headD none <;> simp [optMax, fastMax_eq_max]
        rw [hidem]; exact htc
      exact ⟨by simp only [join, List.length_map]; exact hb.1, vecMonoShape_map_max hb.1 hb.2 hs htc'⟩
  | a :: b :: r, [t], w, pref, degs, tails, ha, hb, htc => by
    cases w with
    | zero => have := ha.1; simp at this
    | succ w' =>
      have ht : optPowLe t (optMax pref (tails.headD none)) :=
        optPowLe_mono hb.2 (optLe_optMax_right _ _)
      have htc' : TailClosed (w' + 1) (optMax pref (tails.headD none)) degs tails := by
        unfold TailClosed at htc ⊢
        have hidem : optMax (optMax pref (tails.headD none)) (tails.headD none) =
            optMax pref (tails.headD none) := by
          cases pref <;> cases tails.headD none <;> simp [optMax, fastMax_eq_max]
        rw [hidem]; exact htc
      have hcomm : (a :: b :: r).map (Max.max · t) = (a :: b :: r).map (Max.max t) := by
        refine List.map_congr_left fun x _ => ?_
        cases x; cases t
        change Power.mk (Max.max _ _) (Max.max _ _ - Max.max _ _) = Power.mk (Max.max _ _) (Max.max _ _ - Max.max _ _)
        congr 1 <;> omega
      show VecMonoLe ((a :: b :: r).map (Max.max · t)) _ _ _
      rw [hcomm]
      exact ⟨by simp only [List.length_map]; exact ha.1, vecMonoShape_map_max ha.1 ha.2 ht htc'⟩
  | a :: b :: r, c :: d :: u, w, pref, degs, tails, ha, hb, htc => by
    cases w with
    | zero => have := ha.1; simp at this
    | succ w' =>
      have hlenA : (b :: r).length ≤ w' := by have := ha.1; simp at this ⊢; omega
      have hlenB : (d :: u).length ≤ w' := by have := hb.1; simp at this ⊢; omega
      have ih := vecMonoLe_join_max (w := w') (pref := optMax pref (tails.headD none))
        ⟨hlenA, ha.2.2⟩ ⟨hlenB, hb.2.2⟩ htc.2.2
      have hne : join Max.max (b :: r) (d :: u) ≠ [] := join_ne_nil (by simp)
      rcases List.exists_cons_of_ne_nil hne with ⟨h, tl, hEq⟩
      show VecMonoLe (Max.max a c :: join Max.max (b :: r) (d :: u)) (w' + 1) degs tails
      rw [hEq] at ih ⊢
      refine ⟨by have h1 := ih.1; simp only [List.length_cons] at h1 ⊢; omega, ?_, ih.2⟩
      have hm := optPowLe_max ha.2.1 hb.2.1
      rwa [optMax_self] at hm

private theorem vec_put_le {a : Monomial} {B : List Monomial} {w : ℕ} {degs tails : List (Option ℕ)}
    (ha : VecMonoLe a w degs tails) (hB : ∀ b ∈ B, VecMonoLe b w degs tails) :
    ∀ b ∈ put a B, VecMonoLe b w degs tails := by
  intro b hb
  unfold put at hb
  split at hb
  · exact hB b hb
  · rcases List.mem_cons.mp hb with rfl | hf
    · exact ha
    · exact hB b (List.mem_filter.mp hf).1

theorem vec_maximal_le {A : List Monomial} {w : ℕ} {degs tails : List (Option ℕ)}
    (hA : ∀ a ∈ A, VecMonoLe a w degs tails) :
    ∀ a ∈ maximal A, VecMonoLe a w degs tails := by
  induction A with
  | nil => intro _ h; cases h
  | cons a r ih => exact vec_put_le (hA a (List.mem_cons_self ..)) (ih fun b hb => hA b (List.mem_cons_of_mem a hb))

private theorem vec_absorb_le {a : Monomial} {B : List Monomial} {w : ℕ} {degs tails : List (Option ℕ)}
    (ha : VecMonoLe a w degs tails) (hB : ∀ b ∈ B, VecMonoLe b w degs tails)
    (htc : TailClosed w none degs tails) :
    ∀ b ∈ absorb a B, VecMonoLe b w degs tails := by
  unfold absorb
  split
  · exact vec_put_le ha hB
  · rename_i hnot
    have hne' : B ≠ [] := by
      intro h; subst h
      have : (decide (([ ] : List Monomial).length < Monomial.room) || ([] : List Monomial).any a.ble) = true := by
        simp [Monomial.room]
      exact hnot this
    have hcm : closest a B ∈ B := by
      have haux : ∀ (l : List Monomial) (acc : Option (ℕ × Monomial)),
          (∀ p, acc = some p → p.2 ∈ B) → (∀ x ∈ l, x ∈ B) → (acc.isSome ∨ l ≠ []) →
          ∃ p, l.foldl (fun best b => let loss := 2 * joinDeg a b - b.sum.deg
            if best.all (loss < ·.1) then some (loss, b) else best) acc = some p ∧ p.2 ∈ B := by
        intro l; induction l with
        | nil =>
          intro acc hacc _ hor
          rcases hor with hs | hn
          · cases acc with | none => simp at hs | some p => exact ⟨p, rfl, hacc p rfl⟩
          · exact absurd rfl hn
        | cons x r ih =>
          intro acc hacc hmem _
          simp only [List.foldl_cons]
          let nxt := let loss := 2 * joinDeg a x - x.sum.deg
            if acc.all (loss < ·.1) then some (loss, x) else acc
          have hnxt : ∀ p, nxt = some p → p.2 ∈ B := by
            intro p hp; dsimp only [nxt] at hp; split at hp
            · cases hp; exact hmem x (List.mem_cons_self ..)
            · exact hacc p hp
          have hsome : nxt.isSome := by
            dsimp only [nxt]; split
            · rfl
            · cases acc with | none => contradiction | some _ => rfl
          exact ih nxt hnxt (fun y hy => hmem y (List.mem_cons_of_mem x hy)) (Or.inl hsome)
      rcases haux B none (fun _ h => by cases h) (fun _ h => h) (Or.inr hne') with ⟨p, hp, hmem⟩
      unfold closest; rw [hp]; exact hmem
    have hjoin : VecMonoLe (join Max.max a (closest a B)) w degs tails :=
      vecMonoLe_join_max ha (hB _ hcm) htc
    exact vec_put_le hjoin hB

theorem vec_prune_le {A : List Monomial} {w : ℕ} {degs tails : List (Option ℕ)}
    (hA : ∀ a ∈ A, VecMonoLe a w degs tails) (htc : TailClosed w none degs tails) :
    ∀ a ∈ prune A, VecMonoLe a w degs tails := by
  have hsorted : ∀ a ∈ sorted A, VecMonoLe a w degs tails := by
    intro a ha
    unfold sorted at ha
    rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
    have hp' := (List.mergeSort_perm _ _).subset hp
    rcases List.mem_map.mp hp' with ⟨x, hx, hEq⟩
    cases hEq
    exact hA x hx
  have hfold : ∀ l : List Monomial, (∀ a ∈ l, VecMonoLe a w degs tails) →
      ∀ a ∈ l.foldr absorb [], VecMonoLe a w degs tails := by
    intro l hl
    induction l with
    | nil => intro _ h; cases h
    | cons x r ih =>
      exact vec_absorb_le (hl x (List.mem_cons_self ..)) (ih fun y hy => hl y (List.mem_cons_of_mem x hy)) htc
  exact hfold (sorted A) hsorted

theorem vec_union_le {A B : List Monomial} {w : ℕ} {degs tails : List (Option ℕ)}
    (hA : ∀ a ∈ A, VecMonoLe a w degs tails) (hB : ∀ b ∈ B, VecMonoLe b w degs tails)
    (htc : TailClosed w none degs tails) :
    ∀ c ∈ union A B, VecMonoLe c w degs tails := by
  have hfoldPut : ∀ (xs ys : List Monomial),
      (∀ x ∈ xs, VecMonoLe x w degs tails) → (∀ y ∈ ys, VecMonoLe y w degs tails) →
      ∀ z ∈ xs.foldr put ys, VecMonoLe z w degs tails := by
    intro xs; induction xs with
    | nil => intro _ _ hy; exact hy
    | cons x r ih =>
      intro ys hx hy
      exact vec_put_le (hx x (List.mem_cons_self ..)) (ih ys (fun u hu => hx u (List.mem_cons_of_mem x hu)) hy)
  unfold union
  generalize hC : (if A.length ≤ B.length then A.foldr put B else B.foldr put A) = C
  have hC_le : ∀ z ∈ C, VecMonoLe z w degs tails := by
    rw [← hC]; split
    · exact hfoldPut A B hA hB
    · exact hfoldPut B A hB hA
  dsimp only
  split
  · exact hC_le
  · have hsorted : ∀ z ∈ sorted C, VecMonoLe z w degs tails := by
      intro z hz
      unfold sorted at hz
      rcases List.mem_map.mp hz with ⟨p, hp, rfl⟩
      have hp' := (List.mergeSort_perm _ _).subset hp
      rcases List.mem_map.mp hp' with ⟨x, hx, hEq⟩
      cases hEq
      exact hC_le x hx
    have hlow : ∀ z ∈ ((sorted C).splitAt (C.length - Monomial.room)).1, VecMonoLe z w degs tails := by
      intro z hz; simp only [List.splitAt_eq] at hz; exact hsorted z (List.mem_of_mem_take hz)
    have hhigh : ∀ z ∈ ((sorted C).splitAt (C.length - Monomial.room)).2, VecMonoLe z w degs tails := by
      intro z hz; simp only [List.splitAt_eq] at hz; exact hsorted z (List.mem_of_mem_drop hz)
    have hfold : ∀ (xs ys : List Monomial),
        (∀ x ∈ xs, VecMonoLe x w degs tails) → (∀ y ∈ ys, VecMonoLe y w degs tails) →
        ∀ z ∈ xs.foldr absorb ys, VecMonoLe z w degs tails := by
      intro xs; induction xs with
      | nil => intro _ _ hy; exact hy
      | cons x r ih =>
        intro ys hx hy
        exact vec_absorb_le (hx x (List.mem_cons_self ..)) (ih ys (fun u hu => hx u (List.mem_cons_of_mem x hu)) hy) htc
    exact hfold _ _ hlow hhigh

/-! ### `Monomial.join (· + ·)` in Linear Time `O(w)` -/

def vMulVecsGo : ℕ → Option ℕ → Option ℕ →
    List (Option ℕ) → List (Option ℕ) → List (Option ℕ) → List (Option ℕ) →
    List (Option ℕ) × List (Option ℕ)
  | 0, _, _, _, _, _, _ => ([], [])
  | w' + 1, pPref, qPref, pd, pt, qd, qt =>
    let pp := optMax pPref (pt.headD none)
    let qp := optMax qPref (qt.headD none)
    let d := optLogAdd (optMax (pd.headD none) pp) (optMax (qd.headD none) qp)
    let t := optLogAdd pp qp
    let (dr, tr) := vMulVecsGo w' pp qp pd.tail pt.tail qd.tail qt.tail
    (d :: dr, t :: tr)

/-- O(w) monomial-product vector merge with O(1) fast path when both `tails = []`! -/
def vMulVecs (w : ℕ) (pd pt qd qt : List (Option ℕ)) : List (Option ℕ) × List (Option ℕ) :=
  match pt, qt with
  | [], [] => (listOptZipAdd pd qd, [])
  | _, _ => vMulVecsGo w none none pd pt qd qt

private theorem vMulVecsGo_tailClosed :
    ∀ (w : ℕ) (pPref qPref : Option ℕ) (pd pt qd qt : List (Option ℕ)),
      TailClosed w (optLogAdd pPref qPref)
        (vMulVecsGo w pPref qPref pd pt qd qt).1 (vMulVecsGo w pPref qPref pd pt qd qt).2
  | 0, _, _, _, _, _, _ => trivial
  | w' + 1, pPref, qPref, pd, pt, qd, qt => by
    unfold vMulVecsGo TailClosed
    dsimp only [List.headD_cons, List.tail_cons]
    have hle1 : optLe (optLogAdd pPref qPref) (optLogAdd (optMax pPref (pt.headD none)) (optMax qPref (qt.headD none))) :=
      optLogAdd_mono (optLe_optMax_left _ _) (optLe_optMax_left _ _)
    have hmax : optMax (optLogAdd pPref qPref) (optLogAdd (optMax pPref (pt.headD none)) (optMax qPref (qt.headD none))) =
        optLogAdd (optMax pPref (pt.headD none)) (optMax qPref (qt.headD none)) := by
      cases h1 : optLogAdd pPref qPref with
      | none => rfl
      | some a =>
        cases h2 : optLogAdd (optMax pPref (pt.headD none)) (optMax qPref (qt.headD none)) with
        | none => rw [h1, h2] at hle1; exact False.elim hle1
        | some b =>
          rw [h1, h2] at hle1; simp only [optLe] at hle1
          simp only [optMax, fastMax_eq_max]; congr 1; omega
    rw [hmax]
    refine ⟨optLogAdd_mono (optLe_optMax_right _ _) (optLe_optMax_right _ _), optLe_refl _, ?_⟩
    exact vMulVecsGo_tailClosed w' _ _ pd.tail pt.tail qd.tail qt.tail

theorem vMulVecs_tailClosed (w : ℕ) (pd pt qd qt : List (Option ℕ)) :
    TailClosed w none (vMulVecs w pd pt qd qt).1 (vMulVecs w pd pt qd qt).2 := by
  unfold vMulVecs
  cases pt with
  | nil =>
    cases qt with
    | nil => exact tailClosed_nil_tails w _
    | cons _ _ => exact vMulVecsGo_tailClosed w none none pd [] qd _
  | cons _ _ => exact vMulVecsGo_tailClosed w none none pd _ qd qt

private theorem vecMonoShape_join_add_notail :
    ∀ {a b : Monomial} {pd qd : List (Option ℕ)},
      VecMonoShape a pd [] → VecMonoShape b qd [] →
      VecMonoShape (join (· + ·) a b) (listOptZipAdd pd qd) []
  | [], b, pd, qd, _, hb =>
    hb.mono (by
      have h : ∀ x y : List (Option ℕ), listOptLe y (listOptZipAdd x y) := by
        intro x; induction x with
        | nil => intro y; exact listOptLe_refl y
        | cons _ _ ih => intro y; cases y with
          | nil => trivial
          | cons _ _ => exact ⟨optLe_optLogAdd_right _ _, ih _⟩
      exact h pd qd) trivial
  | a :: ar, [], pd, qd, ha, _ =>
    ha.mono (by
      have h : ∀ x y : List (Option ℕ), listOptLe x (listOptZipAdd x y) := by
        intro x; induction x with
        | nil => intro _; trivial
        | cons _ _ ih => intro y; cases y with
          | nil => exact listOptLe_refl _
          | cons _ _ => exact ⟨optLe_optLogAdd_left _ _, ih _⟩
      exact h pd qd) trivial
  | [s], c :: cr, pd, qd, ha, hb => by
    change s = 0 at ha; subst ha
    have hmap : (c :: cr).map (0 + ·) = c :: cr := by
      refine List.map_id'' (fun x => power_add_zero_left x) _
    show VecMonoShape ((c :: cr).map (0 + ·)) _ []
    rw [hmap]
    exact hb.mono (by
      have h : ∀ x y : List (Option ℕ), listOptLe y (listOptZipAdd x y) := by
        intro x; induction x with
        | nil => intro y; exact listOptLe_refl y
        | cons _ _ ih => intro y; cases y with
          | nil => trivial
          | cons _ _ => exact ⟨optLe_optLogAdd_right _ _, ih _⟩
      exact h pd qd) trivial
  | a :: b :: r, [t], pd, qd, ha, hb => by
    change t = 0 at hb; subst hb
    have hmap : (a :: b :: r).map (· + 0) = a :: b :: r := by
      refine List.map_id'' (fun x => power_add_zero_right x) _
    show VecMonoShape ((a :: b :: r).map (· + 0)) _ []
    rw [hmap]
    exact ha.mono (by
      have h : ∀ x y : List (Option ℕ), listOptLe x (listOptZipAdd x y) := by
        intro x; induction x with
        | nil => intro _; trivial
        | cons _ _ ih => intro y; cases y with
          | nil => exact listOptLe_refl _
          | cons _ _ => exact ⟨optLe_optLogAdd_left _ _, ih _⟩
      exact h pd qd) trivial
  | a :: b :: r, c :: d :: u, pd, qd, ha, hb => by
    have ih := vecMonoShape_join_add_notail ha.2 hb.2
    have hne : join (· + ·) (b :: r) (d :: u) ≠ [] := join_ne_nil (by simp)
    rcases List.exists_cons_of_ne_nil hne with ⟨h, tl, hEq⟩
    show VecMonoShape ((a + c) :: join (· + ·) (b :: r) (d :: u)) (listOptZipAdd pd qd) []
    rw [hEq] at ih ⊢
    refine ⟨?_, ?_⟩
    · rw [listOptZipAdd_headD]; exact optPowLe_add ha.1 hb.1
    · rw [listOptZipAdd_tail]; exact ih

private theorem vecMonoShape_map_add_left :
    ∀ {b : Monomial} {w : ℕ} {s : Power} {pPref qPref : Option ℕ}
      {pd pt qd qt : List (Option ℕ)},
      b.length ≤ w → VecMonoShape b qd qt → optPowLe s pPref →
      VecMonoShape (b.map (s + ·)) (vMulVecsGo w pPref qPref pd pt qd qt).1 (vMulVecsGo w pPref qPref pd pt qd qt).2
  | [], _, _, _, _, _, _, _, _, _, _, _ => trivial
  | [c], w, s, pPref, qPref, pd, pt, qd, qt, hlen, hb, hs => by
    cases w with
    | zero => simp at hlen
    | succ w' =>
      simp only [List.map_cons, List.map_nil, vMulVecsGo, VecMonoShape, List.headD_cons]
      exact optPowLe_add (optPowLe_mono hs (optLe_optMax_left _ _))
        (optPowLe_mono hb (optLe_optMax_right _ _))
  | c :: d :: r, w, s, pPref, qPref, pd, pt, qd, qt, hlen, hb, hs => by
    cases w with
    | zero => simp at hlen
    | succ w' =>
      simp only [List.map_cons, vMulVecsGo, VecMonoShape, List.headD_cons, List.tail_cons]
      have hlen' : (d :: r).length ≤ w' := by simp at hlen ⊢; omega
      refine ⟨optPowLe_add
        (optPowLe_mono hs (optLe_trans (optLe_optMax_left _ _) (optLe_optMax_right _ _)))
        (optPowLe_mono hb.1 (optLe_optMax_left _ _)),
        vecMonoShape_map_add_left hlen' hb.2 (optPowLe_mono hs (optLe_optMax_left _ _))⟩

private theorem vecMonoShape_map_add_right :
    ∀ {a : Monomial} {w : ℕ} {t : Power} {pPref qPref : Option ℕ}
      {pd pt qd qt : List (Option ℕ)},
      a.length ≤ w → VecMonoShape a pd pt → optPowLe t qPref →
      VecMonoShape (a.map (· + t)) (vMulVecsGo w pPref qPref pd pt qd qt).1 (vMulVecsGo w pPref qPref pd pt qd qt).2
  | [], _, _, _, _, _, _, _, _, _, _, _ => trivial
  | [s], w, t, pPref, qPref, pd, pt, qd, qt, hlen, ha, ht => by
    cases w with
    | zero => simp at hlen
    | succ w' =>
      simp only [List.map_cons, List.map_nil, vMulVecsGo, VecMonoShape, List.headD_cons]
      exact optPowLe_add (optPowLe_mono ha (optLe_optMax_right _ _))
        (optPowLe_mono ht (optLe_optMax_left _ _))
  | a :: b :: r, w, t, pPref, qPref, pd, pt, qd, qt, hlen, ha, ht => by
    cases w with
    | zero => simp at hlen
    | succ w' =>
      simp only [List.map_cons, vMulVecsGo, VecMonoShape, List.headD_cons, List.tail_cons]
      have hlen' : (b :: r).length ≤ w' := by simp at hlen ⊢; omega
      refine ⟨optPowLe_add
        (optPowLe_mono ha.1 (optLe_optMax_left _ _))
        (optPowLe_mono ht (optLe_trans (optLe_optMax_left _ _) (optLe_optMax_right _ _))),
        vecMonoShape_map_add_right hlen' ha.2 (optPowLe_mono ht (optLe_optMax_left _ _))⟩

private theorem vecMonoShape_join_add_go :
    ∀ {a b : Monomial} {w : ℕ} {pPref qPref : Option ℕ} {pd pt qd qt : List (Option ℕ)},
      a.length ≤ w → b.length ≤ w → VecMonoShape a pd pt → VecMonoShape b qd qt →
      VecMonoShape (join (· + ·) a b) (vMulVecsGo w pPref qPref pd pt qd qt).1 (vMulVecsGo w pPref qPref pd pt qd qt).2
  | [], b, w, pPref, qPref, pd, pt, qd, qt, _, hlenB, _, hb => by
    have hmap : b.map ((0 : Power) + ·) = b := List.map_id'' power_add_zero_left b
    rw [show join (· + ·) [] b = b from rfl, ← hmap]
    exact vecMonoShape_map_add_left hlenB hb (optPowLe_zero _)
  | a :: ar, [], w, pPref, qPref, pd, pt, qd, qt, hlenA, _, ha, _ => by
    have hmap : (a :: ar).map (· + (0 : Power)) = a :: ar := List.map_id'' power_add_zero_right _
    rw [show join (· + ·) (a :: ar) [] = a :: ar from rfl, ← hmap]
    exact vecMonoShape_map_add_right hlenA ha (optPowLe_zero _)
  | [s], c :: cr, w, pPref, qPref, pd, pt, qd, qt, _, hlenB, ha, hb => by
    cases w with
    | zero => simp at hlenB
    | succ w' =>
      have hs : optPowLe s (optMax pPref (pt.headD none)) := optPowLe_mono ha (optLe_optMax_right _ _)
      have hidem : optMax (optMax pPref (pt.headD none)) (pt.headD none) = optMax pPref (pt.headD none) := by
        cases pPref <;> cases pt.headD none <;> simp [optMax, fastMax_eq_max]
      show VecMonoShape ((c :: cr).map (s + ·)) _ _
      cases cr with
      | nil =>
        simp only [List.map_cons, List.map_nil, vMulVecsGo, VecMonoShape, List.headD_cons]
        exact optPowLe_add hs (optPowLe_mono hb (optLe_optMax_right _ _))
      | cons d dr =>
        simp only [List.map_cons, vMulVecsGo, VecMonoShape, List.headD_cons, List.tail_cons]
        have hlen' : (d :: dr).length ≤ w' := by simp at hlenB ⊢; omega
        exact ⟨optPowLe_add (optPowLe_mono hs (optLe_optMax_right _ _)) (optPowLe_mono hb.1 (optLe_optMax_left _ _)),
          vecMonoShape_map_add_left hlen' hb.2 hs⟩
  | a :: b :: r, [t], w, pPref, qPref, pd, pt, qd, qt, hlenA, _, ha, hb => by
    cases w with
    | zero => simp at hlenA
    | succ w' =>
      have ht : optPowLe t (optMax qPref (qt.headD none)) := optPowLe_mono hb (optLe_optMax_right _ _)
      show VecMonoShape ((a :: b :: r).map (· + t)) _ _
      simp only [List.map_cons, vMulVecsGo, VecMonoShape, List.headD_cons, List.tail_cons]
      have hlen' : (b :: r).length ≤ w' := by simp at hlenA ⊢; omega
      exact ⟨optPowLe_add (optPowLe_mono ha.1 (optLe_optMax_left _ _)) (optPowLe_mono ht (optLe_optMax_right _ _)),
        vecMonoShape_map_add_right hlen' ha.2 ht⟩
  | a :: b :: r, c :: d :: u, w, pPref, qPref, pd, pt, qd, qt, hlenA, hlenB, ha, hb => by
    cases w with
    | zero => simp at hlenA
    | succ w' =>
      have hlenA' : (b :: r).length ≤ w' := by simp at hlenA ⊢; omega
      have hlenB' : (d :: u).length ≤ w' := by simp at hlenB ⊢; omega
      have ih := vecMonoShape_join_add_go hlenA' hlenB' ha.2 hb.2
        (pPref := optMax pPref (pt.headD none)) (qPref := optMax qPref (qt.headD none))
      have hne : join (· + ·) (b :: r) (d :: u) ≠ [] := join_ne_nil (by simp)
      rcases List.exists_cons_of_ne_nil hne with ⟨h, tl, hEq⟩
      show VecMonoShape ((a + c) :: join (· + ·) (b :: r) (d :: u)) _ _
      rw [hEq] at ih ⊢
      simp only [vMulVecsGo, VecMonoShape, List.headD_cons, List.tail_cons]
      exact ⟨optPowLe_add (optPowLe_mono ha.1 (optLe_optMax_left _ _)) (optPowLe_mono hb.1 (optLe_optMax_left _ _)), ih⟩

theorem vecMonoLe_join_add {a b : Monomial} {w1 w2 : ℕ} {pd pt qd qt : List (Option ℕ)}
    (ha : VecMonoLe a w1 pd pt) (hb : VecMonoLe b w2 qd qt) :
    let w := fastMax w1 w2
    let (d, t) := vMulVecs w pd pt qd qt
    VecMonoLe (join (· + ·) a b) w d t := by
  have hlen : (join (· + ·) a b).length ≤ fastMax w1 w2 := by
    rw [fastMax_eq_max]
    have hj : ∀ x y : Monomial, (join (· + ·) x y).length ≤ Max.max x.length y.length := by
      intro x; induction x with
      | nil => intro y; simp [join]
      | cons p pr ih =>
        intro y; cases y with
        | nil => simp [join]
        | cons q qr =>
          cases pr with
          | nil => simp [join]
          | cons p' pr' =>
            cases qr with
            | nil => simp [join]
            | cons q' qr' =>
              have := ih (q' :: qr')
              simp only [join, List.length_cons] at this ⊢; omega
    have := hj a b; have := ha.1; have := hb.1; omega
  refine ⟨hlen, ?_⟩
  cases pt with
  | nil =>
    cases qt with
    | nil => exact vecMonoShape_join_add_notail ha.2 hb.2
    | cons _ _ =>
      have hw1 : a.length ≤ fastMax w1 w2 := le_trans ha.1 (le_fastMax_left _ _)
      have hw2 : b.length ≤ fastMax w1 w2 := le_trans hb.1 (le_fastMax_right _ _)
      exact vecMonoShape_join_add_go hw1 hw2 ha.2 hb.2
  | cons _ _ =>
    have hw1 : a.length ≤ fastMax w1 w2 := le_trans ha.1 (le_fastMax_left _ _)
    have hw2 : b.length ≤ fastMax w1 w2 := le_trans hb.1 (le_fastMax_right _ _)
    exact vecMonoShape_join_add_go hw1 hw2 ha.2 hb.2

theorem vec_products_le {A B : List Monomial} {w1 w2 : ℕ} {pd pt qd qt : List (Option ℕ)}
    (hA : ∀ a ∈ A, VecMonoLe a w1 pd pt) (hB : ∀ b ∈ B, VecMonoLe b w2 qd qt) :
    let w := fastMax w1 w2
    let (d, t) := vMulVecs w pd pt qd qt
    ∀ c ∈ products A B, VecMonoLe c w d t := by
  dsimp only
  intro c hc
  have hAB : ∀ a ∈ A, VecMonoLe a (fastMax w1 w2) (vMulVecs (fastMax w1 w2) pd pt qd qt).1 (vMulVecs (fastMax w1 w2) pd pt qd qt).2 := by
    intro a ha
    have h0 : VecMonoLe [] w2 qd qt := ⟨Nat.zero_le _, trivial⟩
    have hj := vecMonoLe_join_add (hA a ha) h0
    have heq : join (· + ·) a [] = a := by cases a <;> rfl
    rw [heq] at hj; exact hj
  have hBA : ∀ b ∈ B, VecMonoLe b (fastMax w1 w2) (vMulVecs (fastMax w1 w2) pd pt qd qt).1 (vMulVecs (fastMax w1 w2) pd pt qd qt).2 := by
    intro b hb
    have h0 : VecMonoLe [] w1 pd pt := ⟨Nat.zero_le _, trivial⟩
    exact vecMonoLe_join_add h0 (hB b hb)
  unfold products at hc
  split at hc
  · exact hBA c hc
  · split at hc
    · exact hAB c hc
    · refine vec_prune_le ?_ (vMulVecs_tailClosed _ _ _ _ _) c hc
      intro x hx
      rcases List.mem_flatMap.mp hx with ⟨a, ha, hx'⟩
      rcases List.mem_map.mp hx' with ⟨b, hb, rfl⟩
      exact vecMonoLe_join_add (hA a ha) (hB b hb)

/-! ## 4. `VecLogSummary`, `VecListLe`, `VecLogPolLe` & Bridges to `LogPolLe` -/

structure VecLogSummary where
  eb    : ℕ
  width : ℕ
  degs  : List (Option ℕ)
  tails : List (Option ℕ)
  count : ℕ
  tiers : ℕ
  deriving DecidableEq, Repr, Inhabited, Hashable

def VecLogSummary.maxEd (s : VecLogSummary) : ℕ :=
  optVal (optMax (listOptMax s.degs) (listOptMax s.tails))

def VecLogSummary.headEd (s : VecLogSummary) : ℕ :=
  optVal (optMax (s.degs.headD none) (s.tails.headD none))

def VecLogSummary.toLogSummary (s : VecLogSummary) : LogSummary :=
  ⟨s.eb, s.width, s.maxEd, s.count, s.tiers⟩

def VecLogSummary.ofLogSummary (ls : LogSummary) : VecLogSummary :=
  if ls.width == 0 then ⟨ls.eb, 0, [], [], ls.count, ls.tiers⟩
  else ⟨ls.eb, ls.width, List.replicate ls.width (some ls.ed), List.replicate ls.width (some ls.ed), ls.count, ls.tiers⟩

def VecLogSummary.Le (a b : VecLogSummary) : Prop :=
  a.eb ≤ b.eb ∧ a.width ≤ b.width ∧ listOptLe a.degs b.degs ∧ listOptLe a.tails b.tails ∧
  a.count ≤ b.count ∧ a.tiers ≤ b.tiers

def VecLogSummary.ble (a b : VecLogSummary) : Bool :=
  Nat.ble a.eb b.eb && Nat.ble a.width b.width &&
  listOptBle a.degs b.degs && listOptBle a.tails b.tails &&
  Nat.ble a.count b.count && Nat.ble a.tiers b.tiers

theorem VecLogSummary.Le.refl (a : VecLogSummary) : a.Le a :=
  ⟨le_refl _, le_refl _, listOptLe_refl _, listOptLe_refl _, le_refl _, le_refl _⟩

theorem VecLogSummary.Le.trans {a b c : VecLogSummary} (h1 : a.Le b) (h2 : b.Le c) : a.Le c :=
  ⟨le_trans h1.1 h2.1, le_trans h1.2.1 h2.2.1, listOptLe_trans h1.2.2.1 h2.2.2.1,
   listOptLe_trans h1.2.2.2.1 h2.2.2.2.1, le_trans h1.2.2.2.2.1 h2.2.2.2.2.1,
   le_trans h1.2.2.2.2.2 h2.2.2.2.2.2⟩

theorem VecLogSummary.le_of_ble {a b : VecLogSummary} (h : a.ble b = true) : a.Le b := by
  unfold VecLogSummary.ble at h
  simp only [Bool.and_eq_true] at h
  exact ⟨Nat.ble_eq.mp h.1.1.1.1.1, Nat.ble_eq.mp h.1.1.1.1.2,
    listOptLe_of_ble h.1.1.1.2, listOptLe_of_ble h.1.1.2,
    Nat.ble_eq.mp h.1.2, Nat.ble_eq.mp h.2⟩

/-- Pointwise max of two `VecLogSummary`s. -/
def VecLogSummary.max (a b : VecLogSummary) : VecLogSummary :=
  ⟨fastMax a.eb b.eb, fastMax a.width b.width,
   listOptZipMax a.degs b.degs, listOptZipMax a.tails b.tails,
   fastMax a.count b.count, fastMax a.tiers b.tiers⟩

theorem VecLogSummary.le_max_left (a b : VecLogSummary) : a.Le (VecLogSummary.max a b) :=
  ⟨le_fastMax_left _ _, le_fastMax_left _ _, listOptLe_zipMax_left _ _, listOptLe_zipMax_left _ _,
   le_fastMax_left _ _, le_fastMax_left _ _⟩

theorem VecLogSummary.le_max_right (a b : VecLogSummary) : b.Le (VecLogSummary.max a b) :=
  ⟨le_fastMax_right _ _, le_fastMax_right _ _, listOptLe_zipMax_right _ _, listOptLe_zipMax_right _ _,
   le_fastMax_right _ _, le_fastMax_right _ _⟩

/-- Tier-list invariant with exact bits `b`, per-variable `(w, degs, tails)`, per-tier `count ≤ m`,
`tiers ≤ n`, and `lead < 2^16`. -/
def VecListLe (l : List Tier) (b w : ℕ) (degs tails : List (Option ℕ)) (m n : ℕ) : Prop :=
  l.length ≤ n ∧
  ∀ t ∈ l, t.factor.bits ≤ b ∧ t.factor.lead < 2 ^ 16 ∧
    t.monos.length ≤ m ∧ ∀ a ∈ t.monos, VecMonoLe a w degs tails

/-- Per-variable log-exponent polynomial invariant. -/
def VecLogPolLe (P : Pol) (s : VecLogSummary) : Prop :=
  VecListLe P.tiers (2 ^ s.eb) s.width s.degs s.tails s.count s.tiers

theorem VecLogPolLe.mono_le {P : Pol} {a b : VecLogSummary} (h : VecLogPolLe P a) (hle : a.Le b) :
    VecLogPolLe P b :=
  ⟨le_trans h.1 hle.2.2.2.2.2, fun t ht =>
    let ⟨hb, hld, hl, hm⟩ := h.2 t ht
    ⟨le_trans hb (Nat.pow_le_pow_right (by omega) hle.1), hld,
     le_trans hl hle.2.2.2.2.1, fun m hm' => (hm m hm').mono hle.2.1 hle.2.2.1 hle.2.2.2.1⟩⟩

theorem VecLogPolLe.mono_ble {P : Pol} {a b : VecLogSummary} (h : VecLogPolLe P a)
    (hble : a.ble b = true) : VecLogPolLe P b :=
  h.mono_le (VecLogSummary.le_of_ble hble)

theorem VecLogPolLe.toLogPolLe {P : Pol} {s : VecLogSummary} (h : VecLogPolLe P s) :
    LogPolLe P s.toLogSummary :=
  ⟨⟨h.1, fun t ht =>
    let ⟨hb, _, hl, hm⟩ := h.2 t ht
    ⟨hb, hl, fun a ha => (hm a ha).toMonoLe⟩⟩,
   fun t ht => (h.2 t ht).2.1⟩

theorem VecLogPolLe.of_logPolLe {P : Pol} {ls : LogSummary} (h : LogPolLe P ls) :
    VecLogPolLe P (VecLogSummary.ofLogSummary ls) := by
  unfold VecLogSummary.ofLogSummary
  by_cases hw : ls.width = 0
  · simp only [hw, beq_self_eq_true, ↓reduceIte]
    refine ⟨h.1.1, fun t ht => ?_⟩
    let ⟨hb, hl, hm⟩ := h.1.2 t ht
    refine ⟨hb, h.2 t ht, hl, fun a ha => ?_⟩
    have h0 : a = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (by rw [← hw]; exact (hm a ha).1))
    subst h0; exact ⟨Nat.zero_le _, trivial⟩
  · simp only [beq_iff_eq, hw, ↓reduceIte]
    refine ⟨h.1.1, fun t ht => ?_⟩
    let ⟨hb, hl, hm⟩ := h.1.2 t ht
    exact ⟨hb, h.2 t ht, hl, fun a ha => ⟨(hm a ha).1, vecMonoShape_of_monoLe (hm a ha)⟩⟩

theorem VecLogPolLe.top_headD_deg_le_pow {P : Pol} {s : VecLogSummary} (h : VecLogPolLe P s) :
    P.top (fun a => (a.headD 0).deg) ≤ 2 ^ s.headEd := by
  unfold Pol.top
  have aux : ∀ l : List Tier, (∀ t ∈ l, ∀ a ∈ t.monos, VecMonoShape a s.degs s.tails) →
      (l.map (·.top (fun a => (a.headD 0).deg))).foldr Max.max 0 ≤ 2 ^ s.headEd := by
    intro l hl; induction l with
    | nil => simp
    | cons t r ih =>
      simp only [List.map_cons, List.foldr_cons]
      have ht : t.top (fun a => (a.headD 0).deg) ≤ 2 ^ s.headEd := by
        unfold Tier.top
        have aux2 : ∀ A : List Monomial, (∀ a ∈ A, VecMonoShape a s.degs s.tails) →
            (A.map (fun a => (a.headD 0).deg)).foldr Max.max 0 ≤ 2 ^ s.headEd := by
          intro A hA; induction A with
          | nil => simp
          | cons a r' iha =>
            simp only [List.map_cons, List.foldr_cons]
            have h1 := vecMonoShape_headD_le (hA a (List.mem_cons_self ..))
            have h2 := iha (fun b hb => hA b (List.mem_cons_of_mem a hb))
            exact max_le h1 h2
        exact aux2 t.monos (hl t (List.mem_cons_self ..))
      exact max_le ht (ih fun u hu => hl u (List.mem_cons_of_mem t hu))
  exact aux P.tiers (fun t ht a ha => ((h.2 t ht).2.2.2 a ha).2)

theorem VecLogPolLe.flat_bits_le_pow {P : Pol} {s : VecLogSummary} (h : VecLogPolLe P s) :
    P.flat.bits ≤ 2 ^ (Max.max s.eb (3 * s.tiers).size + 1) :=
  h.toLogPolLe.flat_bits_le_pow

theorem VecLogPolLe.flat_deg_le_pow {P : Pol} {s : VecLogSummary} (h : VecLogPolLe P s) :
    P.flat.deg ≤ 2 ^ (s.width.size + s.maxEd) :=
  h.toLogPolLe.flat_deg_le_pow

/-! ## 5. `Pol.sum` and All `Pol` Transfer Lemmas for `VecLogPolLe` -/

private theorem vec_cede {P Q : Tier} {b w : ℕ} {degs tails : List (Option ℕ)} {m : ℕ}
    (hP : P.factor.bits ≤ b ∧ P.factor.lead < 2 ^ 16 ∧ P.monos.length ≤ m ∧ ∀ a ∈ P.monos, VecMonoLe a w degs tails)
    (hQ : Q.factor.bits ≤ b ∧ Q.factor.lead < 2 ^ 16 ∧ Q.monos.length ≤ m ∧ ∀ a ∈ Q.monos, VecMonoLe a w degs tails) :
    ((P.cede Q).1.factor.bits ≤ b + 3 ∧ (P.cede Q).1.factor.lead < 2 ^ 16 ∧
      (P.cede Q).1.monos.length ≤ m ∧ ∀ a ∈ (P.cede Q).1.monos, VecMonoLe a w degs tails) ∧
    ((P.cede Q).2.factor.bits ≤ b + 3 ∧ (P.cede Q).2.factor.lead < 2 ^ 16 ∧
      (P.cede Q).2.monos.length ≤ m ∧ ∀ a ∈ (P.cede Q).2.monos, VecMonoLe a w degs tails) := by
  unfold Tier.cede; dsimp only
  split
  · dsimp only
    exact ⟨⟨by omega, hP.2.1, hP.2.2.1, hP.2.2.2⟩, ⟨by omega, hQ.2.1, hQ.2.2.1, hQ.2.2.2⟩⟩
  · dsimp only
    have hadd := factor_bits_add_le Q.factor P.factor
    exact ⟨⟨by omega, hP.2.1, le_trans (List.length_filter_le _ _) hP.2.2.1,
      fun a ha => hP.2.2.2 a (List.mem_filter.mp ha).1⟩,
     ⟨by omega, factor_add_lead_lt _ _, hQ.2.2.1, hQ.2.2.2⟩⟩

private theorem vec_put (θ : ℕ) : ∀ (r : List Tier) (b w : ℕ) (degs tails : List (Option ℕ)) (m : ℕ),
    TailClosed w none degs tails →
    (∀ s ∈ r, s.factor.bits ≤ b ∧ s.factor.lead < 2 ^ 16 ∧ s.monos.length ≤ Max.max m 256 ∧ ∀ a ∈ s.monos, VecMonoLe a w degs tails) →
    ∀ t : Tier, (t.factor.bits ≤ b ∧ t.factor.lead < 2 ^ 16 ∧ t.monos.length ≤ Max.max m 256 ∧ ∀ a ∈ t.monos, VecMonoLe a w degs tails) →
    (Pol.put θ t r).length ≤ r.length + 1 ∧
    ∀ s ∈ Pol.put θ t r, s.factor.bits ≤ b + 3 * r.length + 3 ∧ s.factor.lead < 2 ^ 16 ∧
      s.monos.length ≤ Max.max m 256 ∧ ∀ a ∈ s.monos, VecMonoLe a w degs tails := by
  intro r; induction r with
  | nil =>
    intro b w degs tails m _ _ t ht
    refine ⟨by simp [Pol.put], fun s hs => ?_⟩
    simp only [Pol.put, List.mem_singleton] at hs; subst hs
    exact ⟨by omega, ht.2.1, ht.2.2.1, ht.2.2.2⟩
  | cons s tl ih =>
    intro b w degs tails m htc hr t ht
    have hs := hr s (List.mem_cons_self ..)
    have htl : ∀ x ∈ tl, x.factor.bits ≤ b + 3 ∧ x.factor.lead < 2 ^ 16 ∧ x.monos.length ≤ Max.max m 256 ∧ ∀ a ∈ x.monos, VecMonoLe a w degs tails :=
      fun x hx => let ⟨h1, h2, h3, h4⟩ := hr x (List.mem_cons_of_mem s hx); ⟨by omega, h2, h3, h4⟩
    rw [Pol.put_equation]
    by_cases hnear : Pol.near θ s t = true
    · rw [ite_eq_left hnear]
      refine ⟨by simp, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxr
      · have hfb := factor_bits_add_le s.factor t.factor
        exact ⟨by simp only [Tier.add]; omega, factor_add_lead_lt _ _,
          le_trans (length_union_le_256 s.monos t.monos) (le_max_right _ _),
          vec_union_le hs.2.2.2 ht.2.2.2 htc⟩
      · let ⟨h1, h2, h3, h4⟩ := hr x (List.mem_cons_of_mem s hxr)
        exact ⟨by omega, h2, h3, h4⟩
    · rw [ite_eq_right hnear]
      by_cases hb : s.bits ≤ t.bits
      · rw [ite_eq_left hb]
        let ⟨hc1, hc2⟩ := vec_cede hs ht
        let ⟨hlen, hrec⟩ := ih (b + 3) w degs tails m htc htl (s.cede t).2 hc2
        refine ⟨by simp only [List.length_cons]; omega, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact ⟨by simp only [List.length_cons]; omega, hc1.2.1, hc1.2.2.1, hc1.2.2.2⟩
        · let ⟨h1, h2, h3, h4⟩ := hrec x hxr
          exact ⟨by simp only [List.length_cons]; omega, h2, h3, h4⟩
      · rw [ite_eq_right hb]
        let ⟨hc1, hc2⟩ := vec_cede ht hs
        let ⟨hlen, hrec⟩ := ih (b + 3) w degs tails m htc htl (t.cede s).1 hc1
        refine ⟨by simp only [List.length_cons, Prod.swap]; omega, fun x hx => ?_⟩
        simp only [Prod.swap] at hx
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact ⟨by simp only [List.length_cons]; omega, hc2.2.1, hc2.2.2.1, hc2.2.2.2⟩
        · let ⟨h1, h2, h3, h4⟩ := hrec x hxr
          exact ⟨by simp only [List.length_cons]; omega, h2, h3, h4⟩

private theorem vec_foldr_put (θ : ℕ) : ∀ (l : List Tier) (b w : ℕ) (degs tails : List (Option ℕ)) (m n : ℕ),
    TailClosed w none degs tails →
    VecListLe l b w degs tails (Max.max m 256) n →
    VecListLe (l.foldr (Pol.put θ) []) (b + 3 * (n * n)) w degs tails (Max.max m 256) n := by
  intro l; induction l with
  | nil => intro b w degs tails m n _ _; exact ⟨Nat.zero_le _, fun _ h => by cases h⟩
  | cons t r ih =>
    intro b w degs tails m n htc hl
    have hn : 1 ≤ n := by have := hl.1; simp at this; omega
    have hr : VecListLe r b w degs tails (Max.max m 256) (n - 1) :=
      ⟨by have := hl.1; simp at this; omega, fun s hs => hl.2 s (List.mem_cons_of_mem t hs)⟩
    have hrec := ih b w degs tails m (n - 1) htc hr
    have hrec_len : (r.foldr (Pol.put θ) []).length ≤ n - 1 := hrec.1
    have ht0 := hl.2 t (List.mem_cons_self ..)
    have ht' : t.factor.bits ≤ b + 3 * ((n - 1) * (n - 1)) ∧ t.factor.lead < 2 ^ 16 ∧
        t.monos.length ≤ Max.max m 256 ∧ ∀ a ∈ t.monos, VecMonoLe a w degs tails :=
      ⟨by omega, ht0.2.1, ht0.2.2.1, ht0.2.2.2⟩
    let ⟨hplen, hp⟩ := vec_put θ (r.foldr (Pol.put θ) []) (b + 3 * ((n - 1) * (n - 1))) w degs tails m htc hrec.2 t ht'
    refine ⟨by simp only [List.foldr_cons]; omega, fun s hs => ?_⟩
    simp only [List.foldr_cons] at hs
    let ⟨h1, h2, h3, h4⟩ := hp s hs
    have hsq : (n - 1) * (n - 1) + (n - 1) + 1 ≤ n * n := by
      rcases n with _ | k
      · omega
      · simp only [Nat.add_sub_cancel]; nlinarith
    exact ⟨by omega, h2, h3, h4⟩

private theorem vec_foldr_add : ∀ (l : List Tier) (b w : ℕ) (degs tails : List (Option ℕ)),
    TailClosed w none degs tails →
    (∀ s ∈ l, s.factor.bits ≤ b ∧ s.factor.lead < 2 ^ 16 ∧ ∀ a ∈ s.monos, VecMonoLe a w degs tails) →
    (l.foldr Tier.add ⟨1, []⟩).factor.bits ≤ b + 3 * l.length ∧
    (l.foldr Tier.add ⟨1, []⟩).factor.lead < 2 ^ 16 ∧
    (l.foldr Tier.add ⟨1, []⟩).monos.length ≤ 256 ∧
    ∀ a ∈ (l.foldr Tier.add ⟨1, []⟩).monos, VecMonoLe a w degs tails := by
  intro l; induction l with
  | nil =>
    intro b w degs tails _ _
    have h1 : (1 : Factor).bits = 0 := by decide
    exact ⟨by simp [h1], factor_one_lead_lt, by simp, fun _ h => by cases h⟩
  | cons t r ih =>
    intro b w degs tails htc hl
    have ht := hl t (List.mem_cons_self ..)
    have hr := ih b w degs tails htc (fun x hx => hl x (List.mem_cons_of_mem t hx))
    have hadd_b := factor_bits_add_le t.factor (r.foldr Tier.add ⟨1, []⟩).factor
    exact ⟨by simp only [List.foldr_cons, Tier.add, List.length_cons]; omega,
      factor_add_lead_lt _ _, length_union_le_256 t.monos _,
      vec_union_le ht.2.2 hr.2.2.2 htc⟩

private theorem vec_join : ∀ (ts : List ℕ) (l : List Tier) (b w : ℕ) (degs tails : List (Option ℕ)) (m n : ℕ),
    TailClosed w none degs tails →
    VecListLe l b w degs tails (Max.max m 256) n →
    VecListLe (Pol.join l ts) (b + ts.length * (3 * (n * n)) + 3 * n) w degs tails (Max.max m 256) 3 := by
  intro ts; induction ts with
  | nil =>
    intro l b w degs tails m n htc hl
    have hf := vec_foldr_add l b w degs tails htc (fun t ht => ⟨(hl.2 t ht).1, (hl.2 t ht).2.1, (hl.2 t ht).2.2.2⟩)
    refine ⟨by simp [Pol.join], fun s hs => ?_⟩
    simp only [Pol.join, List.mem_singleton] at hs; subst hs
    exact ⟨by have := hl.1; simp only [List.length_nil]; omega, hf.2.1, le_trans hf.2.2.1 (le_max_right _ _), hf.2.2.2⟩
  | cons θ r ih =>
    intro l b w degs tails m n htc hl
    simp only [Pol.join]
    have hp := vec_foldr_put θ l b w degs tails m n htc hl
    set l' := l.foldr (Pol.put θ) []
    split
    · rename_i hle3
      refine ⟨hle3, fun s hs => ?_⟩
      let ⟨h1, h2, h3, h4⟩ := hp.2 s hs
      have hmul : 3 * (n * n) ≤ (θ :: r).length * (3 * (n * n)) := by
        simp only [List.length_cons]; nlinarith
      exact ⟨by omega, h2, h3, h4⟩
    · have hrec := ih l' (b + 3 * (n * n)) w degs tails m n htc hp
      refine ⟨hrec.1, fun s hs => ?_⟩
      let ⟨h1, h2, h3, h4⟩ := hrec.2 s hs
      have hmul : (θ :: r).length * (3 * (n * n)) = 3 * (n * n) + r.length * (3 * (n * n)) := by
        simp only [List.length_cons]; ring
      exact ⟨by omega, h2, h3, h4⟩

private theorem vec_sumBits_le_two_pow (eb n : ℕ) :
    2 ^ eb + 15 * (n * n) + 3 * n ≤ 2 ^ sumBitsExp eb n := by
  have h1 := two_pow_add_nat_le_fast eb (Nat.add (Nat.mul 15 (Nat.mul n n)) (Nat.mul 3 n))
  unfold sumBitsExp
  simp only [Nat.add_eq, Nat.mul_eq] at h1 ⊢
  omega

theorem VecLogPolLe.of_sum {l : List Tier} {eb w : ℕ} {degs tails : List (Option ℕ)} {m n : ℕ}
    (htc : TailClosed w none degs tails)
    (hl : VecListLe l (2 ^ eb) w degs tails m n) :
    VecLogPolLe (Pol.sum l) ⟨sumBitsExp eb n, w, degs, tails, fastMax m 256, 3⟩ := by
  have hl' : VecListLe l (2 ^ eb) w degs tails (Max.max m 256) n :=
    ⟨hl.1, fun t ht => let ⟨h1, h2, h3, h4⟩ := hl.2 t ht; ⟨h1, h2, le_trans h3 (le_max_left _ _), h4⟩⟩
  have hsb : 2 ^ eb + 15 * (n * n) + 3 * n ≤ 2 ^ sumBitsExp eb n := vec_sumBits_le_two_pow eb n
  have h10 : (1 : Factor).bits = 0 := by decide
  have hnil : VecLogPolLe (Pol.one 1 []) ⟨sumBitsExp eb n, w, degs, tails, fastMax m 256, 3⟩ := by
    refine ⟨by simp [Pol.tiers, Pol.one], fun s hs => ?_⟩
    simp only [Pol.tiers, Pol.one, List.mem_singleton] at hs; subst hs
    exact ⟨by simp [h10], factor_one_lead_lt, by simp, fun _ h => by cases h⟩
  have hfin : ∀ xs, VecListLe xs (2 ^ eb + 15 * (n * n) + 3 * n) w degs tails (Max.max m 256) 3 →
      VecLogPolLe (match xs with | [] => Pol.one 1 [] | t :: r => ⟨t, r⟩)
        ⟨sumBitsExp eb n, w, degs, tails, fastMax m 256, 3⟩ := by
    intro xs hxs
    cases xs with
    | nil => exact hnil
    | cons t r =>
      refine ⟨hxs.1, fun s hs => ?_⟩
      let ⟨h1, h2, h3, h4⟩ := hxs.2 s hs
      exact ⟨le_trans h1 hsb, h2, by rw [fastMax_eq_max]; exact h3, h4⟩
  cases l with
  | nil =>
    have hj := vec_join [1, 2, 4, 16, 256] [] (2 ^ eb) w degs tails m n htc hl'
    exact hfin _ ⟨hj.1, fun s hs => let ⟨h1, h2, h3, h4⟩ := hj.2 s hs; ⟨by simp at h1; omega, h2, h3, h4⟩⟩
  | cons t0 r0 =>
    cases r0 with
    | nil =>
      change VecLogPolLe ⟨t0, []⟩ _
      refine ⟨by simp [Pol.tiers], fun s hs => ?_⟩
      let ⟨h1, h2, h3, h4⟩ := hl'.2 s hs
      exact ⟨le_trans h1 (le_trans (by omega) hsb), h2, by rw [fastMax_eq_max]; exact h3, h4⟩
    | cons t1 r1 =>
      have hj := vec_join [1, 2, 4, 16, 256] (t0 :: t1 :: r1) (2 ^ eb) w degs tails m n htc hl'
      exact hfin _ ⟨hj.1, fun s hs => let ⟨h1, h2, h3, h4⟩ := hj.2 s hs; ⟨by simp at h1; omega, h2, h3, h4⟩⟩

/-! ### `add`, `max`, `mul`, `min`, `ite`, `shift`, `side`, `sumHead`, `one`, `self` -/

def vAddCap (s t : VecLogSummary) : VecLogSummary :=
  let w := fastMax s.width t.width
  let dt := vCloseTails w (listOptZipMax s.degs t.degs) (listOptZipMax s.tails t.tails)
  ⟨sumBitsExp (fastMax s.eb t.eb) (Nat.add s.tiers t.tiers),
   w, dt.1, dt.2, fastMax (fastMax s.count t.count) 256, 3⟩

theorem VecLogPolLe.of_add {P Q : Pol} {s t : VecLogSummary}
    (hP : VecLogPolLe P s) (hQ : VecLogPolLe Q t) :
    VecLogPolLe (P.add Q) (vAddCap s t) := by
  let w := fastMax s.width t.width
  let dt := vCloseTails w (listOptZipMax s.degs t.degs) (listOptZipMax s.tails t.tails)
  have hl : VecListLe (P.tiers ++ Q.tiers) (2 ^ fastMax s.eb t.eb) w dt.1 dt.2
      (fastMax s.count t.count) (Nat.add s.tiers t.tiers) := by
    refine ⟨by simp only [List.length_append, Nat.add_eq]; exact Nat.add_le_add hP.1 hQ.1, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hxP | hxQ
    · let ⟨hb, hld, hlen, hm⟩ := hP.2 x hxP
      exact ⟨le_trans hb (Nat.pow_le_pow_right (by omega) (le_fastMax_left _ _)), hld,
        le_trans hlen (le_fastMax_left _ _), fun a ha =>
        ((hm a ha).mono (le_fastMax_left _ _) (listOptLe_zipMax_left _ _) (listOptLe_zipMax_left _ _)).closeTails⟩
    · let ⟨hb, hld, hlen, hm⟩ := hQ.2 x hxQ
      exact ⟨le_trans hb (Nat.pow_le_pow_right (by omega) (le_fastMax_right _ _)), hld,
        le_trans hlen (le_fastMax_right _ _), fun a ha =>
        ((hm a ha).mono (le_fastMax_right _ _) (listOptLe_zipMax_right _ _) (listOptLe_zipMax_right _ _)).closeTails⟩
  exact VecLogPolLe.of_sum (vCloseTails_tailClosed _ _ _) hl

def vMaxCap (s t : VecLogSummary) : VecLogSummary :=
  let w := fastMax s.width t.width
  let dt := vCloseTails w (listOptZipMax s.degs t.degs) (listOptZipMax s.tails t.tails)
  ⟨sumBitsExp (Nat.add (fastMax (fastMax s.eb t.eb) 2) 1) (Nat.add s.tiers t.tiers),
   w, dt.1, dt.2, fastMax (fastMax s.count t.count) 256, 3⟩

private theorem vec_pair : ∀ (l2 l1 : List Tier) (b w : ℕ) (degs tails : List (Option ℕ)) (m : ℕ),
    TailClosed w none degs tails →
    (∀ t ∈ l1, t.factor.bits ≤ b ∧ t.factor.lead < 2 ^ 16 ∧ t.monos.length ≤ m ∧ ∀ a ∈ t.monos, VecMonoLe a w degs tails) →
    (∀ t ∈ l2, t.factor.bits ≤ b ∧ t.factor.lead < 2 ^ 16 ∧ t.monos.length ≤ m ∧ ∀ a ∈ t.monos, VecMonoLe a w degs tails) →
    (Pol.pair l1 l2).length ≤ l1.length + l2.length ∧
    ∀ t ∈ Pol.pair l1 l2, t.factor.bits ≤ b + 2 ∧ t.factor.lead < 2 ^ 16 ∧
      t.monos.length ≤ fastMax m 256 ∧ ∀ a ∈ t.monos, VecMonoLe a w degs tails := by
  intro l2; induction l2 with
  | nil =>
    intro l1 b w degs tails m _ h1 _
    exact ⟨by simp [Pol.pair], fun t ht => let ⟨h1, h2, h3, h4⟩ := h1 t ht; ⟨by omega, h2, le_trans h3 (le_fastMax_left _ _), h4⟩⟩
  | cons t r ih =>
    intro l1 b w degs tails m htc h1 h2
    have ht := h2 t (List.mem_cons_self ..)
    have hr := fun x hx => h2 x (List.mem_cons_of_mem t hx)
    rw [Pol.pair_equation]
    cases hfind : l1.find? (Pol.near 1 t) with
    | none =>
      have hrec := ih l1 b w degs tails m htc h1 hr
      refine ⟨by simp only [List.length_cons]; omega, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact ⟨by omega, ht.2.1, le_trans ht.2.2.1 (le_fastMax_left _ _), ht.2.2.2⟩
      · exact hrec.2 x hxr
    | some s =>
      have hs := h1 s (List.mem_of_find?_eq_some hfind)
      have h1_er : ∀ x ∈ l1.erase s, x.factor.bits ≤ b ∧ x.factor.lead < 2 ^ 16 ∧
          x.monos.length ≤ m ∧ ∀ a ∈ x.monos, VecMonoLe a w degs tails :=
        fun x hx => h1 x (List.mem_of_mem_erase hx)
      have hrec := ih (l1.erase s) b w degs tails m htc h1_er hr
      have hfb := factor_bits_max_le s.factor t.factor
      have her : (l1.erase s).length ≤ l1.length := List.length_erase_le
      refine ⟨by simp only [List.length_cons]; omega, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact ⟨by simp only [Tier.max]; omega, factor_max_lead_lt _ _,
          le_trans (length_union_le_256 s.monos t.monos) (le_fastMax_right _ _),
          vec_union_le hs.2.2.2 ht.2.2.2 htc⟩
      · exact hrec.2 x hxr

theorem VecLogPolLe.of_max {P Q : Pol} {s t : VecLogSummary}
    (hP : VecLogPolLe P s) (hQ : VecLogPolLe Q t) :
    VecLogPolLe (P.max Q) (vMaxCap s t) := by
  let w := fastMax s.width t.width
  let dt := vCloseTails w (listOptZipMax s.degs t.degs) (listOptZipMax s.tails t.tails)
  have h1 : ∀ x ∈ P.tiers, x.factor.bits ≤ 2 ^ fastMax s.eb t.eb ∧ x.factor.lead < 2 ^ 16 ∧
      x.monos.length ≤ fastMax s.count t.count ∧ ∀ a ∈ x.monos, VecMonoLe a w dt.1 dt.2 := by
    intro x hx; let ⟨hb, hld, hlen, hm⟩ := hP.2 x hx
    exact ⟨le_trans hb (Nat.pow_le_pow_right (by omega) (le_fastMax_left _ _)), hld,
      le_trans hlen (le_fastMax_left _ _), fun a ha =>
      ((hm a ha).mono (le_fastMax_left _ _) (listOptLe_zipMax_left _ _) (listOptLe_zipMax_left _ _)).closeTails⟩
  have h2 : ∀ x ∈ Q.tiers, x.factor.bits ≤ 2 ^ fastMax s.eb t.eb ∧ x.factor.lead < 2 ^ 16 ∧
      x.monos.length ≤ fastMax s.count t.count ∧ ∀ a ∈ x.monos, VecMonoLe a w dt.1 dt.2 := by
    intro x hx; let ⟨hb, hld, hlen, hm⟩ := hQ.2 x hx
    exact ⟨le_trans hb (Nat.pow_le_pow_right (by omega) (le_fastMax_right _ _)), hld,
      le_trans hlen (le_fastMax_right _ _), fun a ha =>
      ((hm a ha).mono (le_fastMax_right _ _) (listOptLe_zipMax_right _ _) (listOptLe_zipMax_right _ _)).closeTails⟩
  have hp := vec_pair Q.tiers P.tiers (2 ^ fastMax s.eb t.eb) w dt.1 dt.2 (fastMax s.count t.count)
    (vCloseTails_tailClosed _ _ _) h1 h2
  have hb2 : 2 ^ fastMax s.eb t.eb + 2 ≤ 2 ^ Nat.add (fastMax (fastMax s.eb t.eb) 2) 1 :=
    two_pow_add_two_le_fast _
  have hl : VecListLe (Pol.pair P.tiers Q.tiers) (2 ^ Nat.add (fastMax (fastMax s.eb t.eb) 2) 1) w dt.1 dt.2
      (fastMax (fastMax s.count t.count) 256) (Nat.add s.tiers t.tiers) :=
    ⟨by simp only [Nat.add_eq]; exact le_trans hp.1 (Nat.add_le_add hP.1 hQ.1),
     fun x hx => let ⟨a, b, c, d⟩ := hp.2 x hx; ⟨le_trans a hb2, b, c, d⟩⟩
  have hsum := VecLogPolLe.of_sum (vCloseTails_tailClosed _ _ _) hl
  exact hsum.mono_le ⟨le_refl _, le_refl _, listOptLe_refl _, listOptLe_refl _,
    by simp only [vMaxCap, fastMax_eq_max]; omega, le_refl _⟩

def vMulCap (s t : VecLogSummary) : VecLogSummary :=
  let w := fastMax s.width t.width
  let dt := vMulVecs w s.degs s.tails t.degs t.tails
  ⟨sumBitsExp (Nat.add (fastMax (Nat.add (fastMax s.eb t.eb) 1) 2) 1) (Nat.mul s.tiers t.tiers),
   w, dt.1, dt.2, fastMax (fastMax s.count t.count) 256, 3⟩

theorem VecLogPolLe.of_mul {P Q : Pol} {s t : VecLogSummary}
    (hP : VecLogPolLe P s) (hQ : VecLogPolLe Q t) :
    VecLogPolLe (P.mul Q) (vMulCap s t) := by
  let w := fastMax s.width t.width
  let dt := vMulVecs w s.degs s.tails t.degs t.tails
  have hbe : 2 ^ s.eb + 2 ^ t.eb + 2 ≤ 2 ^ Nat.add (fastMax (Nat.add (fastMax s.eb t.eb) 1) 2) 1 :=
    le_trans (Nat.add_le_add_right (two_pow_add_two_pow_le_fast s.eb t.eb) 2) (two_pow_add_two_le_fast _)
  have hl : VecListLe (P.tiers.flatMap fun x => Q.tiers.map x.mul)
      (2 ^ Nat.add (fastMax (Nat.add (fastMax s.eb t.eb) 1) 2) 1) w dt.1 dt.2
      (fastMax (fastMax s.count t.count) 256) (Nat.mul s.tiers t.tiers) := by
    refine ⟨?_, fun x hx => ?_⟩
    · have hfl : ∀ (xs : List Tier) (f : Tier → List Tier) (k : ℕ),
          (∀ a ∈ xs, (f a).length ≤ k) → (xs.flatMap f).length ≤ xs.length * k := by
        intro xs f k hf; induction xs with
        | nil => simp
        | cons a r ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have := hf a (List.mem_cons_self ..); have := ih fun b hb => hf b (List.mem_cons_of_mem a hb)
          nlinarith
      simp only [Nat.mul_eq]
      exact le_trans (hfl P.tiers _ t.tiers fun a _ => by rw [List.length_map]; exact hQ.1)
        (Nat.mul_le_mul_right _ hP.1)
    · rcases List.mem_flatMap.mp hx with ⟨a, ha, hx'⟩
      rcases List.mem_map.mp hx' with ⟨b, hb, rfl⟩
      let ⟨hab, _, hal, ham⟩ := hP.2 a ha
      let ⟨hbb, _, hbl, hbm⟩ := hQ.2 b hb
      have hmb := factor_bits_mul_le a.factor b.factor
      have hpl := length_products_le_256 a.monos b.monos
      exact ⟨by simp only [Tier.mul]; omega, factor_mul_lead_lt _ _,
        by simp only [Tier.mul, fastMax_eq_max]; omega,
        vec_products_le ham hbm⟩
  have hsum := VecLogPolLe.of_sum (vMulVecs_tailClosed _ _ _ _ _) hl
  exact hsum.mono_le ⟨le_refl _, le_refl _, listOptLe_refl _, listOptLe_refl _,
    by simp only [vMulCap, fastMax_eq_max]; omega, le_refl _⟩

theorem VecLogPolLe.of_min {P Q : Pol} {s t : VecLogSummary}
    (hP : VecLogPolLe P s) (hQ : VecLogPolLe Q t) :
    VecLogPolLe (P.min Q) (VecLogSummary.max s t) := by
  unfold Pol.min; split
  · exact hP.mono_le (VecLogSummary.le_max_left s t)
  · exact hQ.mono_le (VecLogSummary.le_max_right s t)

theorem VecLogPolLe.of_ite {c : Prop} [Decidable c] {P Q : Pol} {s t : VecLogSummary}
    (hP : VecLogPolLe P s) (hQ : VecLogPolLe Q t) :
    VecLogPolLe (if c then P else Q) (VecLogSummary.max s t) := by
  split
  · exact hP.mono_le (VecLogSummary.le_max_left s t)
  · exact hQ.mono_le (VecLogSummary.le_max_right s t)

def vShiftCap (s : VecLogSummary) : VecLogSummary :=
  ⟨s.eb, Nat.add s.width 1,
   match s.degs with | [] => [] | _ => none :: s.degs,
   match s.tails with | [] => [] | _ => none :: s.tails,
   s.count, s.tiers⟩

theorem VecLogPolLe.of_shift {P : Pol} {s : VecLogSummary} (hP : VecLogPolLe P s) :
    VecLogPolLe P.shift (vShiftCap s) := by
  have htiers : P.shift.tiers = P.tiers.map Tier.shift := rfl
  refine ⟨by rw [htiers, List.length_map]; exact hP.1, fun t ht => ?_⟩
  rw [htiers] at ht
  rcases List.mem_map.mp ht with ⟨x, hx, rfl⟩
  let ⟨hxb, hld, hxl, hxm⟩ := hP.2 x hx
  refine ⟨hxb, hld, by dsimp only [vShiftCap, Tier.shift]; rw [List.length_map]; exact hxl, fun a ha => ?_⟩
  rcases List.mem_map.mp ha with ⟨m, hm, rfl⟩
  let ⟨hmw, hms⟩ := hxm m hm
  cases m with
  | nil =>
    refine ⟨by dsimp only [vShiftCap]; simp only [List.length_singleton, Nat.add_eq]; omega, ?_⟩
    exact optPowLe_zero _
  | cons p pr =>
    refine ⟨by dsimp only [vShiftCap]; simp only [List.length_cons, Nat.add_eq] at hmw ⊢; omega, ?_⟩
    dsimp only [vShiftCap]
    have h0 : optPowLe (0 : Power) ((match s.degs with | [] => [] | _ => none :: s.degs).headD none) :=
      optPowLe_zero _
    have hdt : (match s.degs with | [] => [] | _ => none :: s.degs).tail = s.degs := by
      cases s.degs <;> rfl
    have htt : (match s.tails with | [] => [] | _ => none :: s.tails).tail = s.tails := by
      cases s.tails <;> rfl
    exact ⟨h0, by rw [hdt, htt]; exact hms⟩

def vSideCap (s : VecLogSummary) : VecLogSummary :=
  let dt := vCloseTails s.width s.degs.tail
    (match s.tails with | [] => [] | [t0] => [t0] | t0 :: t1 :: tr => optMax t0 t1 :: tr)
  ⟨Nat.add (fastMax (Nat.add (fastMax s.eb s.headEd) 1) 2) 1,
   s.width, dt.1, dt.2, 256, s.tiers⟩

private theorem vec_side_helper {f : Monomial → List Monomial} {P : Pol} {s : VecLogSummary}
    (hP : VecLogPolLe P s)
    (hf : ∀ a, VecMonoLe a s.width s.degs s.tails →
      ∀ b ∈ f a, VecMonoLe b s.width (vSideCap s).degs (vSideCap s).tails) :
    VecLogPolLe (P.side f) (vSideCap s) := by
  have htiers : (P.side f).tiers = P.tiers.map (Tier.side f) := rfl
  refine ⟨by rw [htiers, List.length_map]; exact hP.1, fun t ht => ?_⟩
  rw [htiers] at ht
  rcases List.mem_map.mp ht with ⟨x, hx, rfl⟩
  let ⟨hxb, _, _, hxm⟩ := hP.2 x hx
  have hfm := factor_bits_mul_le x.factor ⟨0, x.top Tier.whole⟩
  have h0 : (Factor.mk 0 (x.top Tier.whole)).bits = x.top Tier.whole := by simp [Factor.bits]
  have htw : x.top Tier.whole ≤ 2 ^ s.headEd := by
    unfold Tier.top
    have aux : ∀ A : List Monomial, (∀ a ∈ A, VecMonoShape a s.degs s.tails) →
        (A.map Tier.whole).foldr Max.max 0 ≤ 2 ^ s.headEd := by
      intro A hA; induction A with
      | nil => simp
      | cons a r ih =>
        simp only [List.map_cons, List.foldr_cons]
        have ha : Tier.whole a ≤ 2 ^ s.headEd := by
          cases a with
          | nil => simp [Tier.whole]
          | cons p pr =>
            cases pr with
            | nil => exact optPowLe_deg_le (optPowLe_mono (hA _ (List.mem_cons_self ..)) (optLe_optMax_right _ _))
            | cons _ _ => simp [Tier.whole]
        exact max_le ha (ih fun b hb => hA b (List.mem_cons_of_mem a hb))
    exact aux x.monos (fun a ha => (hxm a ha).2)
  have hbe : 2 ^ s.eb + 2 ^ s.headEd + 2 ≤ 2 ^ (vSideCap s).eb :=
    le_trans (Nat.add_le_add_right (two_pow_add_two_pow_le_fast s.eb s.headEd) 2) (two_pow_add_two_le_fast _)
  have hpr : ∀ b ∈ prune (x.monos.flatMap f), VecMonoLe b s.width (vSideCap s).degs (vSideCap s).tails :=
    vec_prune_le (fun b hb => by
      rcases List.mem_flatMap.mp hb with ⟨a, ha, hba⟩
      exact hf a (hxm a ha) b hba) (vCloseTails_tailClosed _ _ _)
  exact ⟨by simp only [Tier.side]; omega, factor_mul_lead_lt _ _, length_prune_le_256 _, hpr⟩

theorem VecLogPolLe.of_side_low {P : Pol} {s : VecLogSummary} (hP : VecLogPolLe P s) :
    VecLogPolLe (P.side Tier.low) (vSideCap s) :=
  vec_side_helper hP fun a ha b hb => by
    let dtRaw : List (Option ℕ) × List (Option ℕ) :=
      (s.degs.tail, match s.tails with | [] => [] | [t0] => [t0] | t0 :: t1 :: tr => optMax t0 t1 :: tr)
    have hraw : VecMonoLe b s.width dtRaw.1 dtRaw.2 := by
      rcases a with _ | ⟨x, _ | ⟨y, r⟩⟩
      · simp [Tier.low] at hb
      · simp [Tier.low] at hb; subst hb
        refine ⟨ha.1, ?_⟩
        show optPowLe x (dtRaw.2.headD none)
        dsimp only [dtRaw]
        cases ht : s.tails with
        | nil => rw [ht] at ha; exact ha.2
        | cons t0 tr =>
          cases tr with
          | nil => rw [ht] at ha; exact ha.2
          | cons t1 tr' =>
            rw [ht] at ha
            exact optPowLe_mono ha.2 (optLe_optMax_left _ _)
      · simp [Tier.low] at hb; rcases hb with ⟨_, rfl⟩
        refine ⟨by have := ha.1; simp at this ⊢; omega, ?_⟩
        have htl : listOptLe s.tails.tail dtRaw.2 := by
          dsimp only [dtRaw]
          cases s.tails with
          | nil => trivial
          | cons t0 tr =>
            cases tr with
            | nil => trivial
            | cons t1 tr' => exact ⟨optLe_optMax_right _ _, listOptLe_refl _⟩
        exact ha.2.2.mono (listOptLe_refl _) htl
    exact hraw.closeTails

theorem VecLogPolLe.of_side_high {P : Pol} {s : VecLogSummary} (hP : VecLogPolLe P s) :
    VecLogPolLe (P.side Tier.high) (vSideCap s) :=
  vec_side_helper hP fun a ha b hb => by
    let dtRaw : List (Option ℕ) × List (Option ℕ) :=
      (s.degs.tail, match s.tails with | [] => [] | [t0] => [t0] | t0 :: t1 :: tr => optMax t0 t1 :: tr)
    have hraw : VecMonoLe b s.width dtRaw.1 dtRaw.2 := by
      rcases a with _ | ⟨x, _ | ⟨y, r⟩⟩
      · simp [Tier.high] at hb
      · simp [Tier.high] at hb
      · simp [Tier.high] at hb; rcases hb with ⟨_, rfl⟩
        refine ⟨by have := ha.1; simp at this ⊢; omega, ?_⟩
        have htl : listOptLe s.tails.tail dtRaw.2 := by
          dsimp only [dtRaw]
          cases s.tails with
          | nil => trivial
          | cons t0 tr =>
            cases tr with
            | nil => trivial
            | cons t1 tr' => exact ⟨optLe_optMax_right _ _, listOptLe_refl _⟩
        exact ha.2.2.mono (listOptLe_refl _) htl
    exact hraw.closeTails

def vSumHeadCap (s : VecLogSummary) : VecLogSummary :=
  let w := fastMax s.width 2
  let h0 := optMax (optMax (s.degs.headD none) (s.tails.headD none)) (some 0)
  let degs0 := h0 :: s.degs.tail
  let tails0 := match s.tails with
    | [] => []
    | [t0] => [t0, t0]
    | t0 :: t1 :: tr => t0 :: optMax t0 t1 :: tr
  let dt := vCloseTails w degs0 tails0
  ⟨Nat.add (fastMax (Nat.add (fastMax s.eb s.headEd) 1) (fastSize (Nat.add (fastSize (Nat.add s.count 1)) 3))) 1,
   w, dt.1, dt.2, 256, s.tiers⟩

theorem VecLogPolLe.of_sumHead {P : Pol} {s : VecLogSummary} (hP : VecLogPolLe P s) :
    VecLogPolLe P.sumHead (vSumHeadCap s) := by
  have htiers : P.sumHead.tiers = P.tiers.map Tier.sumHead := rfl
  let w := fastMax s.width 2
  let h0 := optMax (optMax (s.degs.headD none) (s.tails.headD none)) (some 0)
  let degs0 := h0 :: s.degs.tail
  let tails0 := match s.tails with | [] => [] | [t0] => [t0, t0] | t0 :: t1 :: tr => t0 :: optMax t0 t1 :: tr
  have hdegs_le : listOptLe s.degs degs0 := by
    dsimp only [degs0, h0]
    cases hd : s.degs with
    | nil => trivial
    | cons d0 dr =>
      simp only [List.headD_cons, List.tail_cons]
      exact ⟨optLe_trans (optLe_optMax_left _ _) (optLe_optMax_left _ _), listOptLe_refl _⟩
  have htails_le : listOptLe s.tails tails0 := by
    dsimp only [tails0]
    cases s.tails with
    | nil => trivial
    | cons t0 tr => cases tr with
      | nil => exact ⟨optLe_refl _, trivial⟩
      | cons t1 tr' => exact ⟨optLe_refl _, optLe_optMax_right _ _, listOptLe_refl _⟩
  have h1 : optPowLe (1 : Power) h0 := by
    have h1d : (1 : Power).deg = 1 := by decide
    have h1s : optPowLe (1 : Power) (some 0) := by change (1 : Power).deg ≤ 2 ^ 0; rw [h1d]; decide
    exact optPowLe_mono h1s (optLe_optMax_right _ _)
  have hbump : ∀ a, VecMonoLe a s.width s.degs s.tails →
      ∀ b ∈ Tier.bump a, VecMonoLe b w (vSumHeadCap s).degs (vSumHeadCap s).tails := by
    intro a ha b hb
    have hraw : VecMonoLe b w degs0 tails0 := by
      rcases a with _ | ⟨p, _ | ⟨q, r⟩⟩
      · simp [Tier.bump] at hb; subst hb
        exact ⟨le_fastMax_right _ _, h1, optPowLe_zero _⟩
      · simp [Tier.bump] at hb
        rcases hb with rfl | rfl
        · refine ⟨le_fastMax_right _ _, ?_, optPowLe_zero _⟩
          have hp0 : optPowLe p h0 :=
            optPowLe_mono ha.2 (optLe_trans (optLe_optMax_right _ _) (optLe_optMax_left _ _))
          have hm := optPowLe_max hp0 h1
          rwa [optMax_self] at hm
        · refine ⟨le_fastMax_right _ _, h1, ?_⟩
          show optPowLe p (tails0.tail.headD none)
          dsimp only [tails0]
          cases ht : s.tails with
          | nil => rw [ht] at ha; exact ha.2
          | cons t0 tr =>
            cases tr with
            | nil => rw [ht] at ha; exact ha.2
            | cons t1 tr' =>
              rw [ht] at ha
              exact optPowLe_mono ha.2 (optLe_optMax_left _ _)
      · simp [Tier.bump] at hb; subst hb
        refine ⟨le_trans ha.1 (le_fastMax_left _ _), ?_, ha.2.2.mono (listOptLe_tail hdegs_le) (listOptLe_tail htails_le)⟩
        have hm := optPowLe_max (optPowLe_mono ha.2.1 (listOptLe_headD hdegs_le)) h1
        change optPowLe (Max.max p 1) (optMax h0 h0) at hm
        rwa [optMax_self] at hm
    exact hraw.closeTails
  refine ⟨by rw [htiers, List.length_map]; exact hP.1, fun t ht => ?_⟩
  rw [htiers] at ht
  rcases List.mem_map.mp ht with ⟨x, hx, rfl⟩
  let ⟨hxb, _, hxl, hxm⟩ := hP.2 x hx
  have hfm := factor_bits_mul_le x.factor (Factor.above (x.monos.length + 1) (x.top Tier.whole + 1))
  have hfa := factor_bits_above_le (x.monos.length + 1) (x.top Tier.whole + 1)
  have hsz : (x.monos.length + 1).size ≤ fastSize (Nat.add s.count 1) :=
    le_trans (Nat.size_le_size (Nat.succ_le_succ hxl)) (size_le_fastSize _)
  have htw : x.top Tier.whole ≤ 2 ^ s.headEd := by
    unfold Tier.top
    have aux : ∀ A : List Monomial, (∀ a ∈ A, VecMonoShape a s.degs s.tails) →
        (A.map Tier.whole).foldr Max.max 0 ≤ 2 ^ s.headEd := by
      intro A hA; induction A with
      | nil => simp
      | cons a r ih =>
        simp only [List.map_cons, List.foldr_cons]
        have ha : Tier.whole a ≤ 2 ^ s.headEd := by
          cases a with
          | nil => simp [Tier.whole]
          | cons p pr =>
            cases pr with
            | nil => exact optPowLe_deg_le (optPowLe_mono (hA _ (List.mem_cons_self ..)) (optLe_optMax_right _ _))
            | cons _ _ => simp [Tier.whole]
        exact max_le ha (ih fun b hb => hA b (List.mem_cons_of_mem a hb))
    exact aux x.monos (fun a ha => (hxm a ha).2)
  have hbe : 2 ^ s.eb + (fastSize (Nat.add s.count 1) + 3) + 2 ^ s.headEd ≤ 2 ^ (vSumHeadCap s).eb := by
    have h1' := two_pow_add_two_pow_le_fast s.eb s.headEd
    have h2' := two_pow_add_nat_le_fast (Nat.add (fastMax s.eb s.headEd) 1) (Nat.add (fastSize (Nat.add s.count 1)) 3)
    dsimp only [vSumHeadCap]; simp only [Nat.add_eq] at h1' h2' ⊢; omega
  have hpr : ∀ b ∈ prune (([] :: x.monos).flatMap Tier.bump),
      VecMonoLe b w (vSumHeadCap s).degs (vSumHeadCap s).tails :=
    vec_prune_le (fun b hb => by
      rcases List.mem_flatMap.mp hb with ⟨a, ha, hba⟩
      rcases List.mem_cons.mp ha with rfl | hax
      · exact hbump [] ⟨Nat.zero_le _, trivial⟩ b hba
      · exact hbump a (hxm a hax) b hba) (vCloseTails_tailClosed _ _ _)
  exact ⟨by simp only [Tier.sumHead]; omega, factor_mul_lead_lt _ _, length_prune_le_256 _, hpr⟩

/-! ### `Pol.power`, `Pol.pow`, `Pol.lg` (Sharp Zero-Slop Degree Scaling!) -/

private theorem vec_parts_le : ∀ {a : Monomial} {w : ℕ} {degs tails : List (Option ℕ)},
    VecMonoLe a w degs tails →
    ∀ m ∈ Tier.parts a, VecMonoLe m w (degs.map optClamp0) (tails.map optClamp0)
  | [], _, _, _, _, _, hm => by simp [Tier.parts] at hm
  | [p], w, degs, tails, ha, m, hm => by
    unfold Tier.parts at hm
    split at hm
    · cases hm
    · rename_i hpos
      simp only [List.mem_singleton] at hm; subst hm
      refine ⟨ha.1, ?_⟩
      show optPowLe Power.digits ((tails.map optClamp0).headD none)
      have hhd : (tails.map optClamp0).headD none = optClamp0 (tails.headD none) := by
        cases tails <;> rfl
      rw [hhd]; exact optPowLe_digits_clamp ha.2 hpos
  | p :: q :: r, w, degs, tails, ha, m, hm => by
    unfold Tier.parts at hm
    rcases List.mem_append.mp hm with h1 | h2
    · split at h1
      · cases h1
      · rename_i hpos
        simp only [List.mem_singleton] at h1; subst h1
        refine ⟨by have := ha.1; simp at this ⊢; omega, ?_, optPowLe_zero _⟩
        have hhd : (degs.map optClamp0).headD none = optClamp0 (degs.headD none) := by
          cases degs <;> rfl
        rw [hhd]; exact optPowLe_digits_clamp ha.2.1 hpos
    · rcases List.mem_map.mp h2 with ⟨u, hu, rfl⟩
      have htail : VecMonoLe (q :: r) (w - 1) degs.tail tails.tail :=
        ⟨by have := ha.1; simp at this ⊢; omega, ha.2.2⟩
      have ih := vec_parts_le htail u hu
      have hne : u ≠ [] := by
        intro hu0; subst hu0
        have aux : ∀ x : Monomial, [] ∉ Tier.parts x := by
          intro x; induction x with
          | nil => simp [Tier.parts]
          | cons a tl ihx =>
            cases tl with
            | nil => unfold Tier.parts; split <;> simp
            | cons b r' =>
              unfold Tier.parts; intro hmem
              rcases List.mem_append.mp hmem with ha' | hb'
              · split at ha' <;> simp at ha'
              · rcases List.mem_map.mp hb' with ⟨_, _, hcons⟩; cases hcons
        exact aux (q :: r) hu
      rcases List.exists_cons_of_ne_nil hne with ⟨uh, ut, rfl⟩
      refine ⟨by have := ha.1; have := ih.1; simp at this ⊢; omega, optPowLe_zero _, ?_⟩
      have hdt : (degs.map optClamp0).tail = degs.tail.map optClamp0 := by cases degs <;> rfl
      have htt : (tails.map optClamp0).tail = tails.tail.map optClamp0 := by cases tails <;> rfl
      rw [hdt, htt]; exact ih.2

private theorem vec_powers_le (e : Power) {ed : ℕ} (he : e.deg ≤ 2 ^ ed)
    {a : Monomial} {w : ℕ} {degs tails : List (Option ℕ)}
    (ha : VecMonoLe a w degs tails) :
    ∀ m ∈ Tier.powers e a, VecMonoLe m w (degs.map (optScale ed)) (tails.map (optScale ed)) := by
  intro m hm
  unfold Tier.powers at hm
  split at hm
  · rename_i hlin0
    rcases List.mem_map.mp hm with ⟨u, hu, rfl⟩
    have hpu := vec_parts_le ha u hu
    have hlog : e.log ≤ 2 ^ ed := by unfold Power.deg at he; omega
    have hmap : ∀ {x : Monomial} {ds ts : List (Option ℕ)},
        VecMonoShape x (ds.map optClamp0) (ts.map optClamp0) →
        VecMonoShape (x.map (·.times e.log)) (ds.map (optScale ed)) (ts.map (optScale ed)) := by
      intro x; induction x with
      | nil => intro _ _ _; trivial
      | cons p r ihx =>
        intro ds ts hx
        have hstep : ∀ (o : Option ℕ), optPowLe p (optClamp0 o) → optPowLe (p.times e.log) (optScale ed o) := by
          intro o ho
          cases o with
          | none => subst ho; change (0 : Power).times e.log = 0; unfold Power.times; change Power.mk (0 * _) (0 * _) = Power.mk 0 0; simp
          | some k =>
            show (p.times e.log).deg ≤ 2 ^ Nat.add ed k
            have hdeg : (p.times e.log).deg = p.deg * e.log := by
              unfold Power.times Power.deg; ring
            rw [hdeg]
            have hp1 : p.deg ≤ 1 := ho
            have : p.deg * e.log ≤ 1 * 2 ^ ed := Nat.mul_le_mul hp1 hlog
            exact le_trans (by omega) (Nat.pow_le_pow_right (by omega) (Nat.le_add_right ed k))
        cases r with
        | nil =>
          simp only [List.map_cons, List.map_nil, VecMonoShape] at hx ⊢
          have h1 : (ts.map optClamp0).headD none = optClamp0 (ts.headD none) := by cases ts <;> rfl
          have h2 : (ts.map (optScale ed)).headD none = optScale ed (ts.headD none) := by cases ts <;> rfl
          rw [h1] at hx; rw [h2]; exact hstep _ hx
        | cons q qr =>
          simp only [List.map_cons, VecMonoShape] at hx ⊢
          have h1 : (ds.map optClamp0).headD none = optClamp0 (ds.headD none) := by cases ds <;> rfl
          have h2 : (ds.map (optScale ed)).headD none = optScale ed (ds.headD none) := by cases ds <;> rfl
          have hdt1 : (ds.map optClamp0).tail = ds.tail.map optClamp0 := by cases ds <;> rfl
          have htt1 : (ts.map optClamp0).tail = ts.tail.map optClamp0 := by cases ts <;> rfl
          have hdt2 : (ds.map (optScale ed)).tail = ds.tail.map (optScale ed) := by cases ds <;> rfl
          have htt2 : (ts.map (optScale ed)).tail = ts.tail.map (optScale ed) := by cases ts <;> rfl
          rw [h1, hdt1, htt1] at hx; rw [h2, hdt2, htt2]
          exact ⟨hstep _ hx.1, ihx hx.2⟩
    exact ⟨by rw [List.length_map]; exact hpu.1, hmap hpu.2⟩
  · simp only [List.mem_singleton] at hm; subst hm
    have hmap : ∀ {x : Monomial} {ds ts : List (Option ℕ)},
        VecMonoShape x ds ts →
        VecMonoShape (x.map (fun z => if z.deg = 0 then 0 else z.times e.lin + ⟨0, e.log⟩))
          (ds.map (optScale ed)) (ts.map (optScale ed)) := by
      intro x; induction x with
      | nil => intro _ _ _; trivial
      | cons p r ihx =>
        intro ds ts hx
        cases r with
        | nil =>
          simp only [List.map_cons, List.map_nil, VecMonoShape]
          have h2 : (ts.map (optScale ed)).headD none = optScale ed (ts.headD none) := by cases ts <;> rfl
          rw [h2]; exact optPowLe_scale hx he
        | cons q qr =>
          simp only [List.map_cons, VecMonoShape]
          have h2 : (ds.map (optScale ed)).headD none = optScale ed (ds.headD none) := by cases ds <;> rfl
          have hdt2 : (ds.map (optScale ed)).tail = ds.tail.map (optScale ed) := by cases ds <;> rfl
          have htt2 : (ts.map (optScale ed)).tail = ts.tail.map (optScale ed) := by cases ts <;> rfl
          rw [h2, hdt2, htt2]
          exact ⟨optPowLe_scale hx.1 he, ihx hx.2⟩
    exact ⟨by rw [List.length_map]; exact ha.1, hmap ha.2⟩

def vPowerCap (s : VecLogSummary) (ed : ℕ) : VecLogSummary :=
  match s.degs, s.tails with
  | [], [] =>
    ⟨(lPowerCap ⟨s.eb, s.width, 0, s.count, s.tiers⟩ ed).eb,
     s.width, [], [], fastMax (fastMax s.count (Nat.mul 2 s.width)) 256, fastMax s.tiers 3⟩
  | ds, [] =>
    let ebOut := (lPowerCap ⟨s.eb, s.width, optVal (listOptMax ds), s.count, s.tiers⟩ ed).eb
    let ds' := match ed with | 0 => ds | _ => ds.map (optScale ed)
    ⟨ebOut, s.width, ds', [], fastMax (fastMax s.count (Nat.mul 2 s.width)) 256, fastMax s.tiers 3⟩
  | ds, ts =>
    let ebOut := (lPowerCap s.toLogSummary ed).eb
    let dt := vCloseTails s.width (ds.map (optScale ed)) (ts.map (optScale ed))
    ⟨ebOut, s.width, dt.1, dt.2, fastMax (fastMax s.count (Nat.mul 2 s.width)) 256, fastMax s.tiers 3⟩

private theorem optScale_zero_id : ∀ l : List (Option ℕ), l.map (optScale 0) = l
  | [] => rfl
  | none :: r => by simp [optScale, optScale_zero_id r]
  | some k :: r => by simp [optScale, Nat.add_eq, optScale_zero_id r]

private theorem vPowerCap_eq_raw (s : VecLogSummary) (ed : ℕ) :
    vPowerCap s ed =
    let ebOut := (lPowerCap s.toLogSummary ed).eb
    let dt := vCloseTails s.width (s.degs.map (optScale ed)) (s.tails.map (optScale ed))
    ⟨ebOut, s.width, dt.1, dt.2, fastMax (fastMax s.count (Nat.mul 2 s.width)) 256, fastMax s.tiers 3⟩ := by
  unfold vPowerCap
  cases hd : s.degs with
  | nil =>
    cases ht : s.tails with
    | nil =>
      have hts : s.toLogSummary = ⟨s.eb, s.width, 0, s.count, s.tiers⟩ := by
        simp [VecLogSummary.toLogSummary, VecLogSummary.maxEd, hd, ht, listOptMax, optMax, optVal]
      simp [hts, vCloseTails]
    | cons t tr => rfl
  | cons d dr =>
    cases ht : s.tails with
    | nil =>
      have hts : s.toLogSummary = ⟨s.eb, s.width, optVal (listOptMax (d :: dr)), s.count, s.tiers⟩ := by
        have hopt : optMax (optMax d (listOptMax dr)) none = optMax d (listOptMax dr) := by
          cases optMax d (listOptMax dr) <;> rfl
        unfold VecLogSummary.toLogSummary VecLogSummary.maxEd
        rw [hd, ht]; simp only [listOptMax]; rw [hopt]
      cases ed with
      | zero => rw [hts]; simp only [vCloseTails, List.map_nil, optScale_zero_id]
      | succ ed' => rw [hts]; simp only [vCloseTails, List.map_nil]
    | cons t tr => rfl

theorem VecLogPolLe.of_power_log {P : Pol} {s : VecLogSummary} {e : Power} {ed : ℕ}
    (hP : VecLogPolLe P s) (he : e.deg ≤ 2 ^ ed) :
    VecLogPolLe (P.power e) (vPowerCap s ed) := by
  rw [vPowerCap_eq_raw]
  -- Factor bits, tiers, count come directly from `LogPolLe.of_power_log`!
  have hLog := hP.toLogPolLe.of_power_log he
  -- Per-variable shape comes from `vec_powers_le` + `Pol.sum` preservation!
  have hShape : ∀ t ∈ (P.power e).tiers, ∀ a ∈ t.monos,
      VecMonoLe a s.width (vCloseTails s.width (s.degs.map (optScale ed)) (s.tails.map (optScale ed))).1
        (vCloseTails s.width (s.degs.map (optScale ed)) (s.tails.map (optScale ed))).2 := by
    let dt := vCloseTails s.width (s.degs.map (optScale ed)) (s.tails.map (optScale ed))
    have htc : TailClosed s.width none dt.1 dt.2 := vCloseTails_tailClosed _ _ _
    have hAlone : ∀ x ∈ P.alone, ∀ a ∈ x.monos, VecMonoLe a s.width s.degs s.tails := by
      intro x hx a ha
      unfold Pol.alone at hx
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
      have hprod : products u.monos [] = u.monos := by unfold products; cases u.monos <;> simp
      simp only [Tier.mul, hprod] at ha
      exact (hP.2 u hu).2.2.2 a ha
    unfold Pol.power
    split
    · -- `e.log = 0`, `P.pow e.lin`
      rename_i hlog0
      have hmap : ∀ x ∈ P.alone.map (·.pow e.lin), ∀ a ∈ x.monos, VecMonoLe a s.width dt.1 dt.2 := by
        intro x hx a ha
        rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
        simp only [Tier.pow] at ha
        split at ha
        · cases ha
        · rcases List.mem_map.mp ha with ⟨m, hm, rfl⟩
          have hmu := hAlone u hu m hm
          have hlin : e.lin ≤ 2 ^ ed := by unfold Power.deg at he; omega
          have hms : ∀ {y : Monomial} {ds ts : List (Option ℕ)},
              VecMonoShape y ds ts →
              VecMonoShape (y.map (·.times e.lin)) (ds.map (optScale ed)) (ts.map (optScale ed)) := by
            intro y; induction y with
            | nil => intro _ _ _; trivial
            | cons p pr ihy =>
              intro ds ts hy
              have hstep : ∀ (o : Option ℕ), optPowLe p o → optPowLe (p.times e.lin) (optScale ed o) := by
                intro o ho; cases o with
                | none => subst ho; unfold Power.times; change Power.mk (0 * _) (0 * _) = Power.mk 0 0; simp
                | some k =>
                  show (p.times e.lin).deg ≤ 2 ^ Nat.add ed k
                  have hdeg : (p.times e.lin).deg = p.deg * e.lin := by unfold Power.times Power.deg; ring
                  rw [hdeg]
                  have := Nat.mul_le_mul ho hlin
                  have hpow : 2 ^ k * 2 ^ ed = 2 ^ Nat.add ed k := by rw [← pow_add, Nat.add_comm]; rfl
                  omega
              cases pr with
              | nil =>
                simp only [List.map_cons, List.map_nil, VecMonoShape]
                have h2 : (ts.map (optScale ed)).headD none = optScale ed (ts.headD none) := by cases ts <;> rfl
                rw [h2]; exact hstep _ hy
              | cons q qr =>
                simp only [List.map_cons, VecMonoShape]
                have h2 : (ds.map (optScale ed)).headD none = optScale ed (ds.headD none) := by cases ds <;> rfl
                have hdt2 : (ds.map (optScale ed)).tail = ds.tail.map (optScale ed) := by cases ds <;> rfl
                have htt2 : (ts.map (optScale ed)).tail = ts.tail.map (optScale ed) := by cases ts <;> rfl
                rw [h2, hdt2, htt2]; exact ⟨hstep _ hy.1, ihy hy.2⟩
          exact VecMonoLe.closeTails ⟨by rw [List.length_map]; exact hmu.1, hms hmu.2⟩
      unfold Pol.pow
      split
      · -- `e.lin = 1`: returns `P` itself, and `s.degs ≤ s.degs.map (optScale ed)`!
        intro t ht a ha
        have hle_sc : ∀ l : List (Option ℕ), listOptLe l (l.map (optScale ed)) := by
          intro l; induction l with
          | nil => trivial
          | cons x r ih =>
            refine ⟨?_, ih⟩
            cases x with | none => trivial | some k => show k ≤ Nat.add ed k; simp only [Nat.add_eq]; omega
        exact ((hP.2 t ht).2.2.2 a ha).mono (le_refl _) (hle_sc _) (hle_sc _) |>.closeTails
      · intro t ht a ha
        -- Use `VecLogPolLe.of_sum` with arbitrary large `eb` just to extract `VecMonoLe`!
        let maxB := (P.alone.map (·.pow e.lin)).foldr (fun x acc => Max.max x.factor.bits acc) 0
        have hl : VecListLe (P.alone.map (·.pow e.lin)) (2 ^ maxB.size) s.width dt.1 dt.2
            ((P.alone.map (·.pow e.lin)).foldr (fun x acc => Max.max x.monos.length acc) 0)
            (P.alone.map (·.pow e.lin)).length := by
          refine ⟨le_refl _, fun x hx => ?_⟩
          have hb : x.factor.bits ≤ maxB := by
            have aux : ∀ l : List Tier, ∀ z ∈ l, z.factor.bits ≤ l.foldr (fun y acc => Max.max y.factor.bits acc) 0 := by
              intro l; induction l with | nil => intro _ h; cases h | cons h r ihl =>
                intro z hz; simp only [List.foldr_cons]; rcases List.mem_cons.mp hz with rfl | hr
                · exact le_max_left _ _
                · exact le_trans (ihl z hr) (le_max_right _ _)
            exact aux _ x hx
          have hml : x.monos.length ≤ (P.alone.map (·.pow e.lin)).foldr (fun y acc => Max.max y.monos.length acc) 0 := by
            have aux : ∀ l : List Tier, ∀ z ∈ l, z.monos.length ≤ l.foldr (fun y acc => Max.max y.monos.length acc) 0 := by
              intro l; induction l with | nil => intro _ h; cases h | cons h r ihl =>
                intro z hz; simp only [List.foldr_cons]; rcases List.mem_cons.mp hz with rfl | hr
                · exact le_max_left _ _
                · exact le_trans (ihl z hr) (le_max_right _ _)
            exact aux _ x hx
          have hld : x.factor.lead < 2 ^ 16 := by
            rcases List.mem_map.mp hx with ⟨u, _, rfl⟩; exact factor_pow_lead_lt _ _
          exact ⟨le_trans hb (nat_le_two_pow_size _), hld, hml, hmap x hx⟩
        exact ((VecLogPolLe.of_sum htc hl).2 t ht).2.2.2 a ha
    · -- General `Pol.sum (P.alone.map (·.power e))`
      have hmap : ∀ x ∈ P.alone.map (·.power e), ∀ a ∈ x.monos, VecMonoLe a s.width dt.1 dt.2 := by
        intro x hx a ha
        rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
        refine vec_maximal_le (fun m hm => ?_) a ha
        rcases List.mem_flatMap.mp hm with ⟨z, hz, hmz⟩
        exact (vec_powers_le e he (hAlone u hu z hz) m hmz).closeTails
      intro t ht a ha
      let xs := P.alone.map (·.power e)
      let maxB := xs.foldr (fun x acc => Max.max x.factor.bits acc) 0
      let maxM := xs.foldr (fun x acc => Max.max x.monos.length acc) 0
      have hl : VecListLe xs (2 ^ maxB.size) s.width dt.1 dt.2 maxM xs.length := by
        refine ⟨le_refl _, fun x hx => ?_⟩
        have hb : x.factor.bits ≤ maxB := by
          have aux : ∀ l : List Tier, ∀ z ∈ l, z.factor.bits ≤ l.foldr (fun y acc => Max.max y.factor.bits acc) 0 := by
            intro l; induction l with | nil => intro _ h; cases h | cons h r ihl =>
              intro z hz; simp only [List.foldr_cons]; rcases List.mem_cons.mp hz with rfl | hr
              · exact le_max_left _ _
              · exact le_trans (ihl z hr) (le_max_right _ _)
          exact aux xs x hx
        have hml : x.monos.length ≤ maxM := by
          have aux : ∀ l : List Tier, ∀ z ∈ l, z.monos.length ≤ l.foldr (fun y acc => Max.max y.monos.length acc) 0 := by
            intro l; induction l with | nil => intro _ h; cases h | cons h r ihl =>
              intro z hz; simp only [List.foldr_cons]; rcases List.mem_cons.mp hz with rfl | hr
              · exact le_max_left _ _
              · exact le_trans (ihl z hr) (le_max_right _ _)
          exact aux xs x hx
        have hld : x.factor.lead < 2 ^ 16 := by
          rcases List.mem_map.mp hx with ⟨u, _, rfl⟩; exact factor_mul_lead_lt _ _
        exact ⟨le_trans hb (nat_le_two_pow_size _), hld, hml, hmap x hx⟩
      exact ((VecLogPolLe.of_sum htc hl).2 t ht).2.2.2 a ha
  refine ⟨hLog.1.1, fun t ht => ?_⟩
  let ⟨hb, hl, _⟩ := hLog.1.2 t ht
  exact ⟨hb, hLog.2 t ht, hl, hShape t ht⟩

theorem VecLogPolLe.of_pow_log {P : Pol} {s : VecLogSummary} {k ek : ℕ}
    (hP : VecLogPolLe P s) (hk : k ≤ 2 ^ ek) :
    VecLogPolLe (P.pow k) (vPowerCap s ek) := by
  have heq : P.pow k = P.power ⟨k, 0⟩ := by unfold Pol.power; simp
  rw [heq]
  exact hP.of_power_log (by show k + 0 ≤ 2 ^ ek; omega)

def vLgCap (s : VecLogSummary) : VecLogSummary :=
  let ebOut := (lLgCap s.toLogSummary).eb
  let dt := vCloseTails s.width (s.degs.map optClamp0) (s.tails.map optClamp0)
  ⟨ebOut, s.width, dt.1, dt.2, fastMax (fastMax s.count (Nat.mul 2 s.width)) 256, fastMax s.tiers 3⟩

theorem VecLogPolLe.of_lg {P : Pol} {s : VecLogSummary} (hP : VecLogPolLe P s) :
    VecLogPolLe P.lg (vLgCap s) := by
  have hLog := hP.toLogPolLe.of_lg
  have hShape : ∀ t ∈ P.lg.tiers, ∀ a ∈ t.monos,
      VecMonoLe a s.width (vLgCap s).degs (vLgCap s).tails := by
    let dt := vCloseTails s.width (s.degs.map optClamp0) (s.tails.map optClamp0)
    have htc : TailClosed s.width none dt.1 dt.2 := vCloseTails_tailClosed _ _ _
    have hPow := hP.of_power_log (e := Power.digits) (ed := 0) (by decide)
    -- `P.lg = P.power Power.digits` and `optClamp0 o` bounds `Power.digits.times 1 = Power.digits`!
    -- Even simpler: `P.lg = P.power ⟨0, 1⟩`, and `Tier.powers ⟨0, 1⟩ a = (Tier.parts a).map (·.map (·.times 1))`!
    have hAlone : ∀ x ∈ P.alone, ∀ a ∈ x.monos, VecMonoLe a s.width s.degs s.tails := by
      intro x hx a ha
      unfold Pol.alone at hx
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
      have hprod : products u.monos [] = u.monos := by unfold products; cases u.monos <;> simp
      simp only [Tier.mul, hprod] at ha
      exact (hP.2 u hu).2.2.2 a ha
    have hmap : ∀ x ∈ P.alone.map (·.power Power.digits), ∀ a ∈ x.monos, VecMonoLe a s.width dt.1 dt.2 := by
      intro x hx a ha
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
      refine vec_maximal_le (fun m hm => ?_) a ha
      rcases List.mem_flatMap.mp hm with ⟨z, hz, hmz⟩
      rw [powers_log0 Power.digits z rfl] at hmz
      rcases List.mem_map.mp hmz with ⟨v, hv, rfl⟩
      have hpv := vec_parts_le (hAlone u hu z hz) v hv
      have hid : v.map (fun y => y.times Power.digits.log) = v := by
        refine List.map_id'' (fun y => ?_) v
        cases y; unfold Power.digits Power.times; change Power.mk (_ * 1) (_ * 1) = Power.mk _ _; simp
      rw [hid]; exact hpv.closeTails
    intro t ht a ha
    change t ∈ (Pol.sum (P.alone.map (·.power Power.digits))).tiers at ht
    let xs := P.alone.map (·.power Power.digits)
    let maxB := xs.foldr (fun x acc => Max.max x.factor.bits acc) 0
    let maxM := xs.foldr (fun x acc => Max.max x.monos.length acc) 0
    have hl : VecListLe xs (2 ^ maxB.size) s.width dt.1 dt.2 maxM xs.length := by
      refine ⟨le_refl _, fun x hx => ?_⟩
      have hb : x.factor.bits ≤ maxB := by
        have aux : ∀ l : List Tier, ∀ z ∈ l, z.factor.bits ≤ l.foldr (fun y acc => Max.max y.factor.bits acc) 0 := by
          intro l; induction l with | nil => intro _ h; cases h | cons h r ihl =>
            intro z hz; simp only [List.foldr_cons]; rcases List.mem_cons.mp hz with rfl | hr
            · exact le_max_left _ _
            · exact le_trans (ihl z hr) (le_max_right _ _)
        exact aux xs x hx
      have hml : x.monos.length ≤ maxM := by
        have aux : ∀ l : List Tier, ∀ z ∈ l, z.monos.length ≤ l.foldr (fun y acc => Max.max y.monos.length acc) 0 := by
          intro l; induction l with | nil => intro _ h; cases h | cons h r ihl =>
            intro z hz; simp only [List.foldr_cons]; rcases List.mem_cons.mp hz with rfl | hr
            · exact le_max_left _ _
            · exact le_trans (ihl z hr) (le_max_right _ _)
        exact aux xs x hx
      have hld : x.factor.lead < 2 ^ 16 := by
        rcases List.mem_map.mp hx with ⟨u, _, rfl⟩; exact factor_mul_lead_lt _ _
      exact ⟨le_trans hb (nat_le_two_pow_size _), hld, hml, hmap x hx⟩
    exact ((VecLogPolLe.of_sum htc hl).2 t ht).2.2.2 a ha
  refine ⟨hLog.1.1, fun t ht => ?_⟩
  let ⟨hb, hl, _⟩ := hLog.1.2 t ht
  exact ⟨hb, hLog.2 t ht, hl, hShape t ht⟩

/-! ### `Pol.one`, `Pol.self`, `of_check` -/

theorem VecLogPolLe.of_one {c : Factor} {A : List Monomial} {eb w m : ℕ}
    {degs tails : List (Option ℕ)}
    (hlead : c.lead < 2 ^ 16) (hb : c.bits ≤ 2 ^ eb) (hm : A.length ≤ m)
    (hA : ∀ a ∈ A, VecMonoLe a w degs tails) :
    VecLogPolLe (Pol.one c A) ⟨eb, w, degs, tails, m, 1⟩ := by
  refine ⟨by simp [Pol.tiers, Pol.one], fun t ht => ?_⟩
  simp only [Pol.tiers, Pol.one, List.mem_singleton] at ht; subst ht
  exact ⟨hb, hlead, hm, hA⟩

theorem VecLogPolLe.of_one_1_nil : VecLogPolLe (Pol.one 1 []) ⟨0, 0, [], [], 0, 1⟩ :=
  VecLogPolLe.of_one factor_one_lead_lt (by decide) (by simp) (fun _ h => by cases h)

theorem VecLogPolLe.of_one_const {c : Factor} {eb : ℕ}
    (hlead : c.lead < 2 ^ 16) (hb : c.bits ≤ 2 ^ eb) :
    VecLogPolLe (Pol.one c []) ⟨eb, 0, [], [], 0, 1⟩ :=
  VecLogPolLe.of_one hlead hb (by simp) (fun _ h => by cases h)

def vSelf1Summary (k : ℕ) : VecLogSummary :=
  ⟨0, k + 2, List.replicate k none ++ [some 0], [], 1, 1⟩

def vSelf2Summary (k : ℕ) : VecLogSummary :=
  ⟨0, k + 1, [], List.replicate k none ++ [some 0], 1, 1⟩

private theorem vecMonoShape_self1 : ∀ k : ℕ,
    VecMonoShape (List.replicate k (0 : Power) ++ [1, 0]) (List.replicate k none ++ [some 0]) []
  | 0 => ⟨by show (1 : Power).deg ≤ 2 ^ 0; decide, rfl⟩
  | k + 1 => by
    have hne : List.replicate k (0 : Power) ++ [1, 0] ≠ [] := by simp
    rcases List.exists_cons_of_ne_nil hne with ⟨h, t, hEq⟩
    have ih := vecMonoShape_self1 k
    rw [List.replicate_succ, List.cons_append, hEq]
    rw [hEq] at ih
    exact ⟨rfl, ih⟩

private theorem vecMonoShape_self2 : ∀ k : ℕ,
    VecMonoShape (List.replicate k (0 : Power) ++ [1]) [] (List.replicate k none ++ [some 0])
  | 0 => by show (1 : Power).deg ≤ 2 ^ 0; decide
  | k + 1 => by
    have hne : List.replicate k (0 : Power) ++ [1] ≠ [] := by simp
    rcases List.exists_cons_of_ne_nil hne with ⟨h, t, hEq⟩
    have ih := vecMonoShape_self2 k
    rw [List.replicate_succ, List.cons_append, hEq]
    rw [hEq] at ih
    exact ⟨rfl, ih⟩

theorem VecLogPolLe.of_self_fst (k : ℕ) : VecLogPolLe (Pol.self k).1 (vSelf1Summary k) := by
  refine VecLogPolLe.of_one factor_one_lead_lt (by decide) (by simp) fun a ha => ?_
  simp only [List.mem_singleton] at ha; subst ha
  exact ⟨by simp, vecMonoShape_self1 k⟩

theorem VecLogPolLe.of_self_snd (k : ℕ) : VecLogPolLe (Pol.self k).2 (vSelf2Summary k) := by
  refine VecLogPolLe.of_one factor_one_lead_lt (by decide) (by simp) fun a ha => ?_
  simp only [List.mem_singleton] at ha; subst ha
  exact ⟨by simp, vecMonoShape_self2 k⟩

/-- Decidable exact checker for closed `QL.Pol` constants (e.g. `nat_mul.xcore`, `of_bd.xcore`). -/
def optPowCheck (p : Power) : Option ℕ → Bool
  | none => decide (p = 0)
  | some d => decide (p.deg ≤ 2 ^ d)

def vecMonoShapeCheck : Monomial → List (Option ℕ) → List (Option ℕ) → Bool
  | [], _, _ => true
  | [p], _, tails => optPowCheck p (tails.headD none)
  | p :: q :: r, degs, tails =>
      optPowCheck p (degs.headD none) && vecMonoShapeCheck (q :: r) degs.tail tails.tail

def vecLogPolCheck (P : Pol) (s : VecLogSummary) : Bool :=
  decide (P.tiers.length ≤ s.tiers) &&
  P.tiers.all fun t =>
    decide (t.factor.bits ≤ 2 ^ s.eb) &&
    decide (t.factor.lead < 2 ^ 16) &&
    decide (t.monos.length ≤ s.count) &&
    t.monos.all fun a => decide (a.length ≤ s.width) && vecMonoShapeCheck a s.degs s.tails

private theorem optPowLe_of_check {p : Power} {o : Option ℕ} (h : optPowCheck p o = true) :
    optPowLe p o := by
  cases o with
  | none => exact of_decide_eq_true (p := p = 0) h
  | some d => exact of_decide_eq_true (p := p.deg ≤ 2 ^ d) h

private theorem vecMonoShape_of_check : ∀ {a : Monomial} {ds ts : List (Option ℕ)},
    vecMonoShapeCheck a ds ts = true → VecMonoShape a ds ts
  | [], _, _, _ => trivial
  | [p], _, _, h => optPowLe_of_check h
  | p :: q :: r, _, _, h => by
    simp only [vecMonoShapeCheck, Bool.and_eq_true] at h
    exact ⟨optPowLe_of_check h.1, vecMonoShape_of_check h.2⟩

theorem VecLogPolLe.of_check {P : Pol} {s : VecLogSummary} (h : vecLogPolCheck P s = true) :
    VecLogPolLe P s := by
  unfold vecLogPolCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨h.1, fun t ht => ?_⟩
  have h1 := h.2 t ht
  exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, fun a ha => ⟨(h1.2 a ha).1, vecMonoShape_of_check (h1.2 a ha).2⟩⟩

/-! ## 6. Per-Variable Substitution (`VecSubstLe` & `VecLogPolLe.of_subst`) -/

/-- Per-coordinate substitution invariant: `entries` is a `List (VecLogSummary × VecLogSummary)`
bounding `((σ 0).1, (σ 0).2)`, `((σ 1).1, (σ 1).2)`, ... -/
def VecSubstLe (σ : ℕ → Pol × Pol) : List (VecLogSummary × VecLogSummary) → Prop
  | [] => True
  | (s1, s2) :: rest =>
      (VecLogPolLe (σ 0).1 s1 ∧ VecLogPolLe (σ 0).2 s2) ∧
      VecSubstLe (fun j => σ (j + 1)) rest

def vOneUnit : VecLogSummary := ⟨0, 0, [], [], 0, 1⟩

def vMulCapKeepTiers (s t : VecLogSummary) : VecLogSummary :=
  let w := fastMax s.width t.width
  let dt := vMulVecs w s.degs s.tails t.degs t.tails
  ⟨sumBitsExp (Nat.add (fastMax (Nat.add (fastMax s.eb t.eb) 1) 2) 1) (Nat.mul s.tiers t.tiers),
   w, dt.1, dt.2, fastMax (fastMax s.count t.count) 256, fastMax t.tiers 3⟩

theorem VecLogPolLe.of_mul_keepTiers {P Q : Pol} {s t : VecLogSummary}
    (hP : VecLogPolLe P s) (hQ : VecLogPolLe Q t) :
    VecLogPolLe (P.mul Q) (vMulCapKeepTiers s t) :=
  (hP.of_mul hQ).mono_le ⟨le_refl _, le_refl _, listOptLe_refl _, listOptLe_refl _, le_refl _,
    le_fastMax_right _ _⟩

theorem VecLogPolLe.of_right_mul_keepTiers {Q : Pol} {s t : VecLogSummary}
    (hQ : VecLogPolLe Q t) :
    VecLogPolLe Q (vMulCapKeepTiers s t) := by
  have heb : t.eb ≤ (vMulCapKeepTiers s t).eb := by
    dsimp only [vMulCapKeepTiers, sumBitsExp]
    simp only [fastMax_eq_max, Nat.add_eq]
    omega
  refine ⟨le_trans hQ.1 (le_fastMax_left _ _), fun x hx => ?_⟩
  let ⟨hxb, hld, hxl, hxm⟩ := hQ.2 x hx
  refine ⟨le_trans hxb (Nat.pow_le_pow_right (by omega) heb), hld,
    le_trans hxl (le_trans (le_fastMax_right _ _) (le_fastMax_left _ _)), fun a ha => ?_⟩
  have h0 : VecMonoLe [] s.width s.degs s.tails := ⟨Nat.zero_le _, trivial⟩
  exact vecMonoLe_join_add h0 (hxm a ha)

def vSubstMonStep (d t : Option ℕ) (s1 s2 rCap : VecLogSummary) : VecLogSummary :=
  let withD := match d with
    | none => rCap
    | some dv => vMulCapKeepTiers (vPowerCap s1 dv) rCap
  match t with
  | none => withD
  | some tv => VecLogSummary.max withD (vPowerCap s2 tv)

private theorem vSubstMonStep_right {Q : Pol} (d t : Option ℕ) (s1 s2 rCap : VecLogSummary)
    (hQ : VecLogPolLe Q rCap) :
    VecLogPolLe Q (vSubstMonStep d t s1 s2 rCap) := by
  unfold vSubstMonStep
  have h1 : VecLogPolLe Q (match d with | none => rCap | some dv => vMulCapKeepTiers (vPowerCap s1 dv) rCap) := by
    cases d with
    | none => exact hQ
    | some dv => exact hQ.of_right_mul_keepTiers
  cases t with
  | none => exact h1
  | some _ => exact h1.mono_le (VecLogSummary.le_max_left _ _)

private theorem vSubstMonStep_mul {P Q : Pol} {dv : ℕ} (t : Option ℕ) {s1 s2 rCap : VecLogSummary}
    (hP : VecLogPolLe P (vPowerCap s1 dv)) (hQ : VecLogPolLe Q rCap) :
    VecLogPolLe (P.mul Q) (vSubstMonStep (some dv) t s1 s2 rCap) := by
  unfold vSubstMonStep
  have h1 := hP.of_mul_keepTiers hQ
  cases t with
  | none => exact h1
  | some _ => exact h1.mono_le (VecLogSummary.le_max_left _ _)

private theorem vSubstMonStep_ge_tail (d : Option ℕ) (tv : ℕ) (s1 s2 rCap : VecLogSummary) :
    (vPowerCap s2 tv).Le (vSubstMonStep d (some tv) s1 s2 rCap) :=
  VecLogSummary.le_max_right _ _

/-- Per-monomial substitution cap: walks `degs`, `tails`, `entries` in lockstep,
skipping every `none` coordinate in O(1)! -/
def vSubstMonGo : List (Option ℕ) → List (Option ℕ) →
    List (VecLogSummary × VecLogSummary) → VecLogSummary
  | _, _, [] => vOneUnit
  | [], [], _ => vOneUnit
  | ds, ts, (s1, s2) :: rest =>
    vSubstMonStep (ds.headD none) (ts.headD none) s1 s2 (vSubstMonGo ds.tail ts.tail rest)

private theorem vSubstMonGo_one : ∀ (es : List (VecLogSummary × VecLogSummary)) (ds ts : List (Option ℕ)),
    VecLogPolLe (Pol.one 1 []) (vSubstMonGo ds ts es)
  | [], ds, ts => by
    have h : vSubstMonGo ds ts [] = vOneUnit := by cases ds <;> cases ts <;> rfl
    rw [h]; exact VecLogPolLe.of_one_1_nil
  | (s1, s2) :: rest, [], [] => VecLogPolLe.of_one_1_nil
  | (s1, s2) :: rest, [], t0 :: tr =>
    vSubstMonStep_right _ _ _ _ _ (vSubstMonGo_one rest [] tr)
  | (s1, s2) :: rest, d0 :: dr, ts =>
    vSubstMonStep_right _ _ _ _ _ (vSubstMonGo_one rest dr ts.tail)

private theorem vSubstMonGo_tail {Q : Pol} (ds ts : List (Option ℕ)) (s1 s2 : VecLogSummary)
    (rest : List (VecLogSummary × VecLogSummary))
    (hQ : VecLogPolLe Q (vSubstMonGo ds.tail ts.tail rest)) :
    VecLogPolLe Q (vSubstMonGo ds ts ((s1, s2) :: rest)) := by
  cases ds with
  | nil =>
    cases ts with
    | nil =>
      have h : vSubstMonGo [] [] rest = vOneUnit := by cases rest <;> rfl
      show VecLogPolLe Q vOneUnit
      rw [← h]; exact hQ
    | cons t0 tr => exact vSubstMonStep_right _ _ _ _ _ hQ
  | cons d0 dr => exact vSubstMonStep_right _ _ _ _ _ hQ

theorem VecLogPolLe.of_substMon :
    ∀ {σ : ℕ → Pol × Pol} {entries : List (VecLogSummary × VecLogSummary)}
      {a : Monomial} {ds ts : List (Option ℕ)},
      VecSubstLe σ entries →
      a.length ≤ entries.length →
      VecMonoShape a ds ts →
      VecLogPolLe (Pol.substMon σ 0 a) (vSubstMonGo ds ts entries) := by
  suffices h : ∀ (entries : List (VecLogSummary × VecLogSummary))
      (σ : ℕ → Pol × Pol) (j : ℕ) (a : Monomial) (ds ts : List (Option ℕ)),
      VecSubstLe (fun k => σ (j + k)) entries →
      a.length ≤ entries.length →
      VecMonoShape a ds ts →
      VecLogPolLe (Pol.substMon σ j a) (vSubstMonGo ds ts entries) by
    intro σ entries a ds ts hσ hlen ha
    exact h entries σ 0 a ds ts (by simpa using hσ) hlen ha
  intro entries
  induction entries with
  | nil =>
    intro σ j a ds ts _ hlen _
    have ha0 : a = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst ha0
    have hcap : vSubstMonGo ds ts [] = vOneUnit := by cases ds <;> cases ts <;> rfl
    rw [hcap]
    exact VecLogPolLe.of_one_1_nil
  | cons hd rest ih =>
    rcases hd with ⟨s1, s2⟩
    intro σ j a ds ts hσ hlen ha
    have h0 : VecLogPolLe (σ j).1 s1 ∧ VecLogPolLe (σ j).2 s2 := by simpa using hσ.1
    have hrest : VecSubstLe (fun k => σ (j + 1 + k)) rest := by
      have : (fun k => σ (j + (k + 1))) = (fun k => σ (j + 1 + k)) := by funext k; congr 1; omega
      rw [← this]; exact hσ.2
    have hvOne : VecLogPolLe (Pol.one 1 []) (vSubstMonGo ds ts ((s1, s2) :: rest)) :=
      vSubstMonGo_one ((s1, s2) :: rest) ds ts
    cases a with
    | nil => exact hvOne
    | cons p pr =>
      cases pr with
      | nil =>
        simp only [Pol.substMon]
        split
        · exact hvOne
        · rename_i hne0
          cases hts : ts with
          | nil =>
            rw [hts] at ha; change p = 0 at ha; subst ha; exact absurd power_zero_deg_eq hne0
          | cons t0 tr =>
            rw [hts] at ha
            cases t0 with
            | none => change p = 0 at ha; subst ha; exact absurd power_zero_deg_eq hne0
            | some td =>
              have hpow := h0.2.of_power_log ha
              have hle : (vPowerCap s2 td).Le (vSubstMonGo ds (some td :: tr) ((s1, s2) :: rest)) := by
                cases ds <;> exact vSubstMonStep_ge_tail _ td s1 s2 _
              exact hpow.mono_le hle
      | cons q qr =>
        have hlen' : (q :: qr).length ≤ rest.length := by simp at hlen ⊢; omega
        have hrec := ih σ (j + 1) (q :: qr) ds.tail ts.tail hrest hlen' ha.2
        simp only [Pol.substMon]
        split
        · exact vSubstMonGo_tail ds ts s1 s2 rest hrec
        · rename_i hne0
          cases hds : ds with
          | nil =>
            rw [hds] at ha; have hp0 : p = 0 := ha.1; subst hp0
            exact absurd power_zero_deg_eq hne0
          | cons d0 dr =>
            rw [hds] at ha
            cases d0 with
            | none =>
              have hp0 : p = 0 := ha.1; subst hp0; exact absurd power_zero_deg_eq hne0
            | some dd =>
              have hp := h0.1.of_power_log ha.1
              exact vSubstMonStep_mul (ts.headD none) hp (by rw [hds] at hrec; exact hrec)

def vLargestCap (sm : VecLogSummary) (k : ℕ) : VecLogSummary :=
  let n := fastMax sm.tiers 3
  let nn := Nat.add n n
  let step := Nat.add 2 (Nat.add (Nat.mul 15 (Nat.mul nn nn)) (Nat.mul 3 nn))
  let dt := vCloseTails sm.width sm.degs sm.tails
  ⟨Nat.add (fastMax sm.eb (fastSize (Nat.mul k step))) 1,
   sm.width, dt.1, dt.2, fastMax sm.count 256, n⟩

private theorem VecLogPolLe.of_largest {l : List Pol} {s : VecLogSummary} {k : ℕ}
    (hl : ∀ P ∈ l, VecLogPolLe P s) (hk : l.length ≤ k) :
    VecLogPolLe (Pol.largest l) (vLargestCap s k) := by
  let dt := vCloseTails s.width s.degs s.tails
  have htc : TailClosed s.width none dt.1 dt.2 := vCloseTails_tailClosed _ _ _
  have hL : ∀ P ∈ l, VecLogPolLe P ⟨s.eb, s.width, dt.1, dt.2, s.count, s.tiers⟩ :=
    fun P hP => ⟨(hl P hP).1, fun t ht =>
      let ⟨h1, h2, h3, h4⟩ := (hl P hP).2 t ht
      ⟨h1, h2, h3, fun a ha => (h4 a ha).closeTails⟩⟩
  let n := fastMax s.tiers 3
  let nn := Nat.add n n
  let step := Nat.add 2 (Nat.add (Nat.mul 15 (Nat.mul nn nn)) (Nat.mul 3 nn))
  have hstep2 : 2 ≤ step := by dsimp only [step]; simp only [Nat.add_eq]; omega
  unfold Pol.largest
  split
  · have haux : ∀ xs : List Pol, (∀ P ∈ xs, VecLogPolLe P ⟨s.eb, s.width, dt.1, dt.2, s.count, s.tiers⟩) →
        ((xs.map (·.first)).foldr Tier.max ⟨1, []⟩).factor.bits ≤ 2 ^ s.eb + 2 * xs.length ∧
        ((xs.map (·.first)).foldr Tier.max ⟨1, []⟩).factor.lead < 2 ^ 16 ∧
        ((xs.map (·.first)).foldr Tier.max ⟨1, []⟩).monos.length ≤ 256 ∧
        ∀ a ∈ ((xs.map (·.first)).foldr Tier.max ⟨1, []⟩).monos, VecMonoLe a s.width dt.1 dt.2 := by
      intro xs; induction xs with
      | nil =>
        intro _; have h10 : (1 : Factor).bits = 0 := by decide
        exact ⟨by simp [h10], factor_one_lead_lt, by simp, fun _ h => by cases h⟩
      | cons P r ih =>
        intro hxs
        have hP := (hxs P (List.mem_cons_self ..)).2 P.first (List.mem_cons_self ..)
        have hPb : P.first.factor.bits ≤ 2 ^ s.eb := hP.1
        have hr := ih fun Q hQ => hxs Q (List.mem_cons_of_mem P hQ)
        have hmb := factor_bits_max_le P.first.factor ((r.map (·.first)).foldr Tier.max ⟨1, []⟩).factor
        exact ⟨by simp only [List.map_cons, List.foldr_cons, List.length_cons, Tier.max]; omega,
          factor_max_lead_lt _ _, length_union_le_256 _ _, vec_union_le hP.2.2.2 hr.2.2.2 htc⟩
    have h1 := haux l hL
    have hb : 2 ^ s.eb + 2 * l.length ≤ 2 ^ (vLargestCap s k).eb := by
      have hmul : 2 * l.length ≤ k * step := by
        calc 2 * l.length = l.length * 2 := Nat.mul_comm ..
          _ ≤ k * step := Nat.mul_le_mul hk hstep2
      have h2 := two_pow_add_nat_le_fast s.eb (Nat.mul k step)
      change 2 ^ s.eb + 2 * l.length ≤ 2 ^ Nat.add (fastMax s.eb (fastSize (Nat.mul k step))) 1
      simp only [Nat.mul_eq] at h2 ⊢; omega
    refine ⟨by dsimp only [vLargestCap]; simp [Pol.tiers, fastMax_eq_max], fun t ht => ?_⟩
    simp only [Pol.tiers, List.mem_singleton] at ht; subst ht
    exact ⟨le_trans h1.1 hb, h1.2.1, le_trans h1.2.2.1 (le_fastMax_right _ _), h1.2.2.2⟩
  · have hfold : ∀ xs : List Pol, (∀ P ∈ xs, VecLogPolLe P ⟨s.eb, s.width, dt.1, dt.2, s.count, s.tiers⟩) →
        VecListLe (xs.foldr Pol.max (Pol.one 1 [])).tiers
          (2 ^ s.eb + xs.length * step) s.width dt.1 dt.2 (fastMax s.count 256) n := by
      intro xs; induction xs with
      | nil =>
        intro _; have h10 : (1 : Factor).bits = 0 := by decide
        refine ⟨by dsimp only [n]; simp [Pol.tiers, Pol.one, fastMax_eq_max], fun t ht => ?_⟩
        simp only [List.foldr_nil, Pol.tiers, Pol.one, List.mem_singleton] at ht; subst ht
        exact ⟨by simp [h10], factor_one_lead_lt, by simp, fun _ h => by cases h⟩
      | cons P r ih =>
        intro hxs
        have hP := hxs P (List.mem_cons_self ..)
        have hr := ih fun Q hQ => hxs Q (List.mem_cons_of_mem P hQ)
        set B := 2 ^ s.eb + r.length * step
        have h1 : ∀ x ∈ P.tiers, x.factor.bits ≤ B ∧ x.factor.lead < 2 ^ 16 ∧
            x.monos.length ≤ fastMax s.count 256 ∧ ∀ a ∈ x.monos, VecMonoLe a s.width dt.1 dt.2 := by
          intro x hx; let ⟨a, b, c, d⟩ := hP.2 x hx
          dsimp only at a c
          exact ⟨by omega, b, le_trans c (le_fastMax_left _ _), d⟩
        have hp := vec_pair (r.foldr Pol.max (Pol.one 1 [])).tiers P.tiers B s.width dt.1 dt.2
          (fastMax s.count 256) htc h1 hr.2
        have hlen : (Pol.pair P.tiers (r.foldr Pol.max (Pol.one 1 [])).tiers).length ≤ nn := by
          have hP1 : P.tiers.length ≤ n := le_trans hP.1 (le_fastMax_left _ _)
          have hr1 : (r.foldr Pol.max (Pol.one 1 [])).tiers.length ≤ n := hr.1
          dsimp only [nn]; simp only [Nat.add_eq]; omega
        have hl' : VecListLe (Pol.pair P.tiers (r.foldr Pol.max (Pol.one 1 [])).tiers)
            (B + 2) s.width dt.1 dt.2 (Max.max (fastMax s.count 256) 256) nn :=
          ⟨hlen, fun x hx => let ⟨a, b, c, d⟩ := hp.2 x hx
            ⟨a, b, by rw [fastMax_eq_max] at c; omega, d⟩⟩
        have hj := vec_join [1, 2, 4, 16, 256] (Pol.pair P.tiers (r.foldr Pol.max (Pol.one 1 [])).tiers)
          (B + 2) s.width dt.1 dt.2 (fastMax s.count 256) nn htc hl'
        have hstep_eq : B + 2 + 5 * (3 * (nn * nn)) + 3 * nn = 2 ^ s.eb + (r.length + 1) * step := by
          dsimp only [B, step]; simp only [Nat.add_eq, Nat.mul_eq]; ring
        have hsum_step : VecListLe (Pol.sum (Pol.pair P.tiers (r.foldr Pol.max (Pol.one 1 [])).tiers)).tiers
            (2 ^ s.eb + (r.length + 1) * step) s.width dt.1 dt.2 (fastMax s.count 256) n := by
          have hn3 : 3 ≤ n := le_fastMax_right _ _
          have h10 : (1 : Factor).bits = 0 := by decide
          have hfin : ∀ ys, VecListLe ys (2 ^ s.eb + (r.length + 1) * step) s.width dt.1 dt.2 (Max.max (fastMax s.count 256) 256) 3 →
              VecListLe (match ys with | [] => Pol.one 1 [] | t :: rs => ⟨t, rs⟩).tiers
                (2 ^ s.eb + (r.length + 1) * step) s.width dt.1 dt.2 (fastMax s.count 256) n := by
            intro ys hys; cases ys with
            | nil =>
              refine ⟨by simp [Pol.tiers, Pol.one]; omega, fun t ht => ?_⟩
              simp only [Pol.tiers, Pol.one, List.mem_singleton] at ht; subst ht
              exact ⟨by simp [h10], factor_one_lead_lt, by simp, fun _ h => by cases h⟩
            | cons t rs =>
              refine ⟨le_trans hys.1 hn3, fun u hu => ?_⟩
              let ⟨a, b, c, d⟩ := hys.2 u hu
              exact ⟨a, b, by rw [fastMax_eq_max] at c ⊢; omega, d⟩
          cases hpair : Pol.pair P.tiers (r.foldr Pol.max (Pol.one 1 [])).tiers with
          | nil =>
            rw [hpair] at hj
            exact hfin _ ⟨hj.1, fun u hu => let ⟨a, b, c, d⟩ := hj.2 u hu; ⟨by simp at a; omega, b, c, d⟩⟩
          | cons t0 r0 =>
            cases r0 with
            | nil =>
              rw [hpair] at hl'
              refine ⟨by simp [Pol.sum, Pol.tiers]; omega, fun u hu => ?_⟩
              let ⟨a, b, c, d⟩ := hl'.2 u hu
              exact ⟨by omega, b, by rw [fastMax_eq_max] at c ⊢; omega, d⟩
            | cons t1 r1 =>
              rw [hpair] at hj
              exact hfin _ ⟨hj.1, fun u hu => let ⟨a, b, c, d⟩ := hj.2 u hu; ⟨by simp at a; omega, b, c, d⟩⟩
        exact hsum_step
    have hf := hfold l hL
    have hb : 2 ^ s.eb + l.length * step ≤ 2 ^ (vLargestCap s k).eb := by
      have hmul : l.length * step ≤ k * step := Nat.mul_le_mul_right step hk
      have h2 := two_pow_add_nat_le_fast s.eb (Nat.mul k step)
      change 2 ^ s.eb + l.length * step ≤ 2 ^ Nat.add (fastMax s.eb (fastSize (Nat.mul k step))) 1
      simp only [Nat.mul_eq] at h2 ⊢; omega
    exact ⟨hf.1, fun t ht => let ⟨a, b, c, d⟩ := hf.2 t ht; ⟨le_trans a hb, b, c, d⟩⟩

def vSubstCap (s : VecLogSummary) (entries : List (VecLogSummary × VecLogSummary)) : VecLogSummary :=
  let sm := vSubstMonGo s.degs s.tails entries
  let sl := vLargestCap sm s.count
  let st := vMulCap ⟨s.eb, 0, [], [], 0, 1⟩ sl
  ⟨sumBitsExp st.eb (Nat.mul s.tiers st.tiers), st.width, st.degs, st.tails, fastMax st.count 256, 3⟩

theorem VecLogPolLe.of_subst {P : Pol} {σ : ℕ → Pol × Pol} {s : VecLogSummary}
    {entries : List (VecLogSummary × VecLogSummary)}
    (hP : VecLogPolLe P s) (hσ : VecSubstLe σ entries) (hw : s.width ≤ entries.length) :
    VecLogPolLe (P.subst σ) (vSubstCap s entries) := by
  unfold Pol.subst; dsimp only; rw [Pol.recall_table]
  let sm := vSubstMonGo s.degs s.tails entries
  let sl := vLargestCap sm s.count
  let st := vMulCap ⟨s.eb, 0, [], [], 0, 1⟩ sl
  have htier : ∀ t ∈ P.tiers,
      VecLogPolLe (Pol.mul (Pol.one t.factor []) (Pol.largest (t.monos.map (Pol.substMon σ 0)))) st := by
    intro t ht
    let ⟨htb, hld, htl, htm⟩ := hP.2 t ht
    have h1 : VecLogPolLe (Pol.one t.factor []) ⟨s.eb, 0, [], [], 0, 1⟩ :=
      VecLogPolLe.of_one_const hld htb
    have hml : ∀ Q ∈ t.monos.map (Pol.substMon σ 0), VecLogPolLe Q sm := by
      intro Q hQ
      rcases List.mem_map.mp hQ with ⟨a, ha, rfl⟩
      exact VecLogPolLe.of_substMon hσ (le_trans (htm a ha).1 hw) (htm a ha).2
    have hlen : (t.monos.map (Pol.substMon σ 0)).length ≤ s.count := by rw [List.length_map]; exact htl
    have hlg' : VecLogPolLe (Pol.largest (t.monos.map (Pol.substMon σ 0))) sl :=
      VecLogPolLe.of_largest hml hlen
    exact h1.of_mul hlg'
  have hl : VecListLe (P.tiers.flatMap fun t =>
      (Pol.mul (Pol.one t.factor []) (Pol.largest (t.monos.map (Pol.substMon σ 0)))).tiers)
      (2 ^ st.eb) st.width st.degs st.tails st.count (Nat.mul s.tiers st.tiers) := by
    refine ⟨?_, fun x hx => ?_⟩
    · have hfl : ∀ (xs : List Tier) (f : Tier → List Tier) (k : ℕ),
          (∀ a ∈ xs, (f a).length ≤ k) → (xs.flatMap f).length ≤ xs.length * k := by
        intro xs f k hf; induction xs with
        | nil => simp
        | cons a r ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have := hf a (List.mem_cons_self ..); have := ih fun b hb => hf b (List.mem_cons_of_mem a hb)
          nlinarith
      simp only [Nat.mul_eq]
      exact le_trans (hfl P.tiers _ st.tiers fun t ht => (htier t ht).1) (Nat.mul_le_mul_right _ hP.1)
    · rcases List.mem_flatMap.mp hx with ⟨t, ht, hxt⟩
      exact (htier t ht).2 x hxt
  exact VecLogPolLe.of_sum (vMulVecs_tailClosed _ _ _ _ _) hl

/-! ### 6B. O(1) Closed-Form Substitution Primitives (`constOne`, `logPrefix`, `self`, `cons self`) -/

private theorem vecListLe_mul_linear {P Q : Pol} {b1 b2 w m : ℕ}
    {pd pt qd qt rd rt : List (Option ℕ)}
    (hP : VecListLe P.tiers b1 w pd pt m 3)
    (hQ : VecListLe Q.tiers b2 w qd qt m 3)
    (htc : TailClosed w none rd rt) (hm256 : 256 ≤ m)
    (hjoin : ∀ a b, VecMonoLe a w pd pt → VecMonoLe b w qd qt → VecMonoLe (join (· + ·) a b) w rd rt) :
    VecListLe (P.mul Q).tiers (b1 + b2 + 1244) w rd rt m 3 := by
  let xs := P.tiers.flatMap fun x => Q.tiers.map x.mul
  have hxs_len : xs.length ≤ 9 := by
    have hfl : ∀ (l : List Tier) (f : Tier → List Tier) (k : ℕ),
        (∀ a ∈ l, (f a).length ≤ k) → (l.flatMap f).length ≤ l.length * k := by
      intro l f k hf; induction l with
      | nil => simp
      | cons a r ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have := hf a (List.mem_cons_self ..); have := ih fun b hb => hf b (List.mem_cons_of_mem a hb)
        nlinarith
    have h1 := hfl P.tiers (fun x => Q.tiers.map x.mul) 3 fun _ _ => by rw [List.length_map]; exact hQ.1
    have h2 := hP.1; nlinarith
  have hxs : VecListLe xs (b1 + b2 + 2) w rd rt (Max.max m 256) 9 := by
    refine ⟨hxs_len, fun z hz => ?_⟩
    rcases List.mem_flatMap.mp hz with ⟨x, hx, hz'⟩
    rcases List.mem_map.mp hz' with ⟨y, hy, rfl⟩
    let ⟨hxb, _, _, hxm⟩ := hP.2 x hx
    let ⟨hyb, _, _, hym⟩ := hQ.2 y hy
    have hmb := factor_bits_mul_le x.factor y.factor
    have hpl := length_products_le_256 x.monos y.monos
    have hprod : ∀ c ∈ products x.monos y.monos, VecMonoLe c w rd rt := by
      intro c hc
      unfold products at hc
      split at hc
      · exact hjoin [] c ⟨Nat.zero_le _, trivial⟩ (hym c hc)
      · split at hc
        · have heq : join (· + ·) c [] = c := by cases c <;> rfl
          rw [← heq]; exact hjoin c [] (hxm c hc) ⟨Nat.zero_le _, trivial⟩
        · refine vec_prune_le ?_ htc c hc
          intro u hu
          rcases List.mem_flatMap.mp hu with ⟨a, ha, hu'⟩
          rcases List.mem_map.mp hu' with ⟨b, hb, rfl⟩
          exact hjoin a b (hxm a ha) (hym b hb)
    exact ⟨by simp only [Tier.mul]; omega, factor_mul_lead_lt _ _,
      by simp only [Tier.mul]; omega, hprod⟩
  have hj := vec_join [1, 2, 4, 16, 256] xs (b1 + b2 + 2) w rd rt m 9 htc hxs
  have h10 : (1 : Factor).bits = 0 := by decide
  have hmEq : Max.max m 256 = m := Nat.max_eq_left hm256
  have hfin : ∀ ys, VecListLe ys (b1 + b2 + 1244) w rd rt (Max.max m 256) 3 →
      VecListLe (match ys with | [] => Pol.one 1 [] | t :: r => ⟨t, r⟩).tiers
        (b1 + b2 + 1244) w rd rt m 3 := by
    intro ys hys; cases ys with
    | nil =>
      refine ⟨by simp [Pol.tiers, Pol.one], fun s hs => ?_⟩
      simp only [Pol.tiers, Pol.one, List.mem_singleton] at hs; subst hs
      exact ⟨by simp [h10], factor_one_lead_lt, by simp, fun _ h => by cases h⟩
    | cons t r =>
      refine ⟨hys.1, fun s hs => ?_⟩
      let ⟨a, b, c, d⟩ := hys.2 s hs
      exact ⟨a, b, by rw [hmEq] at c; exact c, d⟩
  change VecListLe (Pol.sum xs).tiers (b1 + b2 + 1244) w rd rt m 3
  unfold Pol.sum
  cases hxsEq : xs with
  | nil =>
    rw [hxsEq] at hj
    exact hfin _ ⟨hj.1, fun s hs => let ⟨a, b, c, d⟩ := hj.2 s hs; ⟨by simp at a; omega, b, c, d⟩⟩
  | cons t0 r0 =>
    cases r0 with
    | nil =>
      rw [hxsEq] at hxs
      refine ⟨by simp [Pol.tiers], fun s hs => ?_⟩
      let ⟨a, b, c, d⟩ := hxs.2 s hs
      exact ⟨by omega, b, by rw [hmEq] at c; exact c, d⟩
    | cons t1 r1 =>
      rw [hxsEq] at hj
      exact hfin _ ⟨hj.1, fun s hs => let ⟨a, b, c, d⟩ := hj.2 s hs; ⟨by simp at a; omega, b, c, d⟩⟩

private theorem two_pow_add_1244_le (ebPow : ℕ) :
    2 ^ ebPow + 1244 ≤ 2 ^ Nat.add (fastMax ebPow 11) 1 := by
  rw [fastMax_eq_max, Nat.add_eq, pow_succ]
  have h1 : 2 ^ ebPow ≤ 2 ^ Max.max ebPow 11 := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : 1244 ≤ 2 ^ Max.max ebPow 11 :=
    le_trans (by decide : 1244 ≤ 2 ^ 11) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  omega

/-- O(1) closed-form cap for `Pol.substMon (fun _ => (Pol.one 1 [], Pol.one 1 [])) j a`. -/
def vSubstConstOneCap (w ed : ℕ) : VecLogSummary :=
  let ebPow := (lPowerCap ⟨0, 0, 0, 0, 1⟩ ed).eb
  let ebStep := Nat.add (fastMax ebPow 11) 1
  ⟨Nat.add (fastSize w) ebStep, 0, [], [], 256, 3⟩

private theorem vec_substMon_constOne_aux (ed : ℕ) :
    ∀ (a : Monomial) (j : ℕ),
      (∀ e ∈ a, e.deg ≤ 2 ^ ed) →
      VecListLe (Pol.substMon (fun _ => (Pol.one 1 [], Pol.one 1 [])) j a).tiers
        (a.length * 2 ^ Nat.add (fastMax (lPowerCap ⟨0, 0, 0, 0, 1⟩ ed).eb 11) 1) 0 [] [] 256 3 := by
  set ebPow := (lPowerCap ⟨0, 0, 0, 0, 1⟩ ed).eb
  set ebStep := Nat.add (fastMax ebPow 11) 1
  have hstep : 2 ^ ebPow + 1244 ≤ 2 ^ ebStep := two_pow_add_1244_le ebPow
  have h10 : (1 : Factor).bits = 0 := by decide
  have hone : ∀ k : ℕ, VecListLe (Pol.one 1 []).tiers (k * 2 ^ ebStep) 0 [] [] 256 3 := by
    intro k; refine ⟨by simp [Pol.tiers, Pol.one], fun s hs => ?_⟩
    simp only [Pol.tiers, Pol.one, List.mem_singleton] at hs; subst hs
    exact ⟨by simp [h10], factor_one_lead_lt, by simp, fun _ h => by cases h⟩
  intro a; induction a with
  | nil => intro j _; exact hone 0
  | cons p pr ih =>
    intro j ha
    cases pr with
    | nil =>
      simp only [Pol.substMon]
      split
      · exact hone 1
      · have hp := VecLogPolLe.of_one_1_nil.of_power_log (ha p (List.mem_cons_self ..))
        have hcap : vPowerCap ⟨0, 0, [], [], 0, 1⟩ ed = ⟨ebPow, 0, [], [], 256, 3⟩ := rfl
        rw [hcap] at hp
        refine ⟨hp.1, fun s hs => ?_⟩
        let ⟨hb, hld, hl, hm⟩ := hp.2 s hs
        change s.factor.bits ≤ 2 ^ ebPow at hb
        exact ⟨by simp only [List.length_singleton, Nat.one_mul]; omega, hld, hl, hm⟩
    | cons q qr =>
      have hrec := ih (j + 1) (fun e he => ha e (List.mem_cons_of_mem p he))
      simp only [Pol.substMon]
      split
      · refine ⟨hrec.1, fun s hs => ?_⟩
        let ⟨hb, hld, hl, hm⟩ := hrec.2 s hs
        have hle : (q :: qr).length * 2 ^ ebStep ≤ (p :: q :: qr).length * 2 ^ ebStep :=
          Nat.mul_le_mul_right _ (by simp)
        exact ⟨le_trans hb hle, hld, hl, hm⟩
      · have hp := VecLogPolLe.of_one_1_nil.of_power_log (ha p (List.mem_cons_self ..))
        have hcap : vPowerCap ⟨0, 0, [], [], 0, 1⟩ ed = ⟨ebPow, 0, [], [], 256, 3⟩ := rfl
        rw [hcap] at hp
        have hmul := vecListLe_mul_linear hp hrec (tailClosed_nil_tails 0 []) (le_refl 256)
          fun x y hx hy => by
            have hx0 : x = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hx.1)
            have hy0 : y = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hy.1)
            subst hx0; subst hy0; exact ⟨le_refl 0, trivial⟩
        refine ⟨hmul.1, fun s hs => ?_⟩
        let ⟨hb, hld, hl, hm⟩ := hmul.2 s hs
        change s.factor.bits ≤ 2 ^ ebPow + (q :: qr).length * 2 ^ ebStep + 1244 at hb
        have hlen : (p :: q :: qr).length * 2 ^ ebStep = (q :: qr).length * 2 ^ ebStep + 2 ^ ebStep := by
          simp only [List.length_cons]; ring
        exact ⟨by rw [hlen]; omega, hld, hl, hm⟩

theorem VecLogPolLe.of_substMon_constOne {σ : ℕ → Pol × Pol} {a : Monomial} {j w ed : ℕ}
    (hσ : ∀ k, σ k = (Pol.one 1 [], Pol.one 1 []))
    (hlen : a.length ≤ w) (ha : ∀ e ∈ a, e.deg ≤ 2 ^ ed) :
    VecLogPolLe (Pol.substMon σ j a) (vSubstConstOneCap w ed) := by
  have hfun : σ = fun _ => (Pol.one 1 [], Pol.one 1 []) := funext hσ
  rw [hfun]
  have haux := vec_substMon_constOne_aux ed a j ha
  have hpow : a.length * 2 ^ Nat.add (fastMax (lPowerCap ⟨0, 0, 0, 0, 1⟩ ed).eb 11) 1 ≤
      2 ^ (vSubstConstOneCap w ed).eb := by
    have h1 := nat_mul_two_pow_le_fast w (Nat.add (fastMax (lPowerCap ⟨0, 0, 0, 0, 1⟩ ed).eb 11) 1)
    exact le_trans (Nat.mul_le_mul_right _ hlen) h1
  exact ⟨haux.1, fun s hs => let ⟨hb, hld, hl, hm⟩ := haux.2 s hs; ⟨le_trans hb hpow, hld, hl, hm⟩⟩

/-- Prefix-only substitution invariant: first `entries.length` slots are bounded by `entries`,
and ALL remaining slots are identically `(Pol.one 1 [], Pol.one 1 [])`. -/
def VecSubstConstOneTail (σ : ℕ → Pol × Pol) : List (VecLogSummary × VecLogSummary) → Prop
  | [] => ∀ j, σ j = (Pol.one 1 [], Pol.one 1 [])
  | (s1, s2) :: rest =>
      (VecLogPolLe (σ 0).1 s1 ∧ VecLogPolLe (σ 0).2 s2) ∧
      VecSubstConstOneTail (fun j => σ (j + 1)) rest

def vSubstMonPrefixGo (w ed : ℕ) : List (VecLogSummary × VecLogSummary) → VecLogSummary
  | [] => vSubstConstOneCap w ed
  | (s1, s2) :: rest =>
      vSubstMonStep (some ed) (some ed) s1 s2 (vSubstMonPrefixGo w ed rest)

private theorem vSubstMonPrefixGo_one (w ed : ℕ) :
    ∀ entries : List (VecLogSummary × VecLogSummary),
      VecLogPolLe (Pol.one 1 []) (vSubstMonPrefixGo w ed entries)
  | [] => VecLogPolLe.of_one_1_nil.mono_le ⟨Nat.zero_le _, Nat.zero_le _, trivial, trivial, Nat.zero_le _, by show 1 ≤ 3; decide⟩
  | (s1, s2) :: rest => vSubstMonStep_right _ _ _ _ _ (vSubstMonPrefixGo_one w ed rest)

theorem VecLogPolLe.of_substMon_logPrefix {σ : ℕ → Pol × Pol}
    {entries : List (VecLogSummary × VecLogSummary)} {a : Monomial} {w ed : ℕ}
    (hσ : VecSubstConstOneTail σ entries)
    (hlen : a.length ≤ w) (ha : ∀ e ∈ a, e.deg ≤ 2 ^ ed) :
    VecLogPolLe (Pol.substMon σ 0 a) (vSubstMonPrefixGo w ed entries) := by
  suffices h : ∀ (es : List (VecLogSummary × VecLogSummary)) (τ : ℕ → Pol × Pol) (j : ℕ) (m : Monomial),
      VecSubstConstOneTail (fun k => τ (j + k)) es →
      m.length ≤ w → (∀ e ∈ m, e.deg ≤ 2 ^ ed) →
      VecLogPolLe (Pol.substMon τ j m) (vSubstMonPrefixGo w ed es) by
    exact h entries σ 0 a (by simpa using hσ) hlen ha
  intro es; induction es with
  | nil =>
    intro τ j m hτ hlm hm
    have hshift : Pol.substMon τ j m = Pol.substMon (fun k => τ (j + k)) 0 m := by
      have aux : ∀ (x : Monomial) (n : ℕ), Pol.substMon τ (j + n) x = Pol.substMon (fun k => τ (j + k)) n x := by
        intro x; induction x with
        | nil => intro _; rfl
        | cons p pr ihx =>
          intro n; cases pr with
          | nil => rfl
          | cons q qr =>
            simp only [Pol.substMon]
            have h1 := ihx (n + 1)
            have heq : j + (n + 1) = j + n + 1 := by omega
            rw [← heq]; split <;> [exact h1; rw [h1]]
      simpa using aux m 0
    rw [hshift]
    exact VecLogPolLe.of_substMon_constOne hτ hlm hm
  | cons hd rest ih =>
    rcases hd with ⟨s1, s2⟩
    intro τ j m hτ hlm hm
    have h0 : VecLogPolLe (τ j).1 s1 ∧ VecLogPolLe (τ j).2 s2 := by simpa using hτ.1
    have hrest : VecSubstConstOneTail (fun k => τ (j + 1 + k)) rest := by
      have : (fun k => τ (j + (k + 1))) = (fun k => τ (j + 1 + k)) := by funext k; congr 1; omega
      rw [← this]; exact hτ.2
    cases m with
    | nil => exact vSubstMonPrefixGo_one w ed ((s1, s2) :: rest)
    | cons p pr =>
      cases pr with
      | nil =>
        simp only [Pol.substMon]
        split
        · exact vSubstMonPrefixGo_one w ed ((s1, s2) :: rest)
        · exact (h0.2.of_power_log (hm p (List.mem_cons_self ..))).mono_le
            (vSubstMonStep_ge_tail (some ed) ed s1 s2 _)
      | cons q qr =>
        have hrec := ih τ (j + 1) (q :: qr) hrest (le_trans (by simp) hlm)
          (fun e he => hm e (List.mem_cons_of_mem p he))
        simp only [Pol.substMon]
        split
        · exact vSubstMonStep_right (some ed) (some ed) s1 s2 _ hrec
        · exact vSubstMonStep_mul (some ed) (h0.1.of_power_log (hm p (List.mem_cons_self ..))) hrec

def vSubstLogPrefixCap (ls : LogSummary) (entries : List (VecLogSummary × VecLogSummary)) : VecLogSummary :=
  let sm := vSubstMonPrefixGo ls.width ls.ed entries
  let sl := vLargestCap sm ls.count
  let st := vMulCap ⟨ls.eb, 0, [], [], 0, 1⟩ sl
  ⟨sumBitsExp st.eb (Nat.mul ls.tiers st.tiers), st.width, st.degs, st.tails, fastMax st.count 256, 3⟩

theorem VecLogPolLe.of_subst_logPrefix {P : Pol} {σ : ℕ → Pol × Pol} {ls : LogSummary}
    {entries : List (VecLogSummary × VecLogSummary)}
    (hP : LogPolLe P ls) (hσ : VecSubstConstOneTail σ entries) :
    VecLogPolLe (P.subst σ) (vSubstLogPrefixCap ls entries) := by
  unfold Pol.subst; dsimp only; rw [Pol.recall_table]
  let sm := vSubstMonPrefixGo ls.width ls.ed entries
  let sl := vLargestCap sm ls.count
  let st := vMulCap ⟨ls.eb, 0, [], [], 0, 1⟩ sl
  have htier : ∀ t ∈ P.tiers,
      VecLogPolLe (Pol.mul (Pol.one t.factor []) (Pol.largest (t.monos.map (Pol.substMon σ 0)))) st := by
    intro t ht
    let ⟨htb, htl, htm⟩ := hP.1.2 t ht
    have h1 : VecLogPolLe (Pol.one t.factor []) ⟨ls.eb, 0, [], [], 0, 1⟩ :=
      VecLogPolLe.of_one_const (hP.2 t ht) htb
    have hml : ∀ Q ∈ t.monos.map (Pol.substMon σ 0), VecLogPolLe Q sm := by
      intro Q hQ
      rcases List.mem_map.mp hQ with ⟨a, ha, rfl⟩
      exact VecLogPolLe.of_substMon_logPrefix hσ (htm a ha).1 (htm a ha).2
    have hlen : (t.monos.map (Pol.substMon σ 0)).length ≤ ls.count := by rw [List.length_map]; exact htl
    exact h1.of_mul (VecLogPolLe.of_largest hml hlen)
  have hl : VecListLe (P.tiers.flatMap fun t =>
      (Pol.mul (Pol.one t.factor []) (Pol.largest (t.monos.map (Pol.substMon σ 0)))).tiers)
      (2 ^ st.eb) st.width st.degs st.tails st.count (Nat.mul ls.tiers st.tiers) := by
    refine ⟨?_, fun x hx => ?_⟩
    · have hfl : ∀ (xs : List Tier) (f : Tier → List Tier) (k : ℕ),
          (∀ a ∈ xs, (f a).length ≤ k) → (xs.flatMap f).length ≤ xs.length * k := by
        intro xs f k hf; induction xs with
        | nil => simp
        | cons a r ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have := hf a (List.mem_cons_self ..); have := ih fun b hb => hf b (List.mem_cons_of_mem a hb)
          nlinarith
      simp only [Nat.mul_eq]
      exact le_trans (hfl P.tiers _ st.tiers fun t ht => (htier t ht).1) (Nat.mul_le_mul_right _ hP.1.1)
    · rcases List.mem_flatMap.mp hx with ⟨t, ht, hxt⟩
      exact (htier t ht).2 x hxt
  exact VecLogPolLe.of_sum (vMulVecs_tailClosed _ _ _ _ _) hl

/-! #### Direct O(1) `P.subst Pol.self` and Direct O(w) `P.subst (Pol.cons Q Pol.self)` -/

private theorem vCloseGo_mono : ∀ (w : ℕ) {p1 p2 : Option ℕ} {d1 d2 t1 t2 : List (Option ℕ)},
    optLe p1 p2 → listOptLe d1 d2 → listOptLe t1 t2 →
    listOptLe (vCloseGo w p1 d1 t1).1 (vCloseGo w p2 d2 t2).1 ∧
    listOptLe (vCloseGo w p1 d1 t1).2 (vCloseGo w p2 d2 t2).2
  | 0, _, _, _, _, _, _, _, _, _ => ⟨trivial, trivial⟩
  | w' + 1, p1, p2, d1, d2, t1, t2, hp, hd, ht => by
    have hp' : optLe (optMax p1 (t1.headD none)) (optMax p2 (t2.headD none)) :=
      optMax_mono hp (listOptLe_headD ht)
    have ih := vCloseGo_mono w' hp' (listOptLe_tail hd) (listOptLe_tail ht)
    exact ⟨⟨optMax_mono (listOptLe_headD hd) hp', ih.1⟩, ⟨hp', ih.2⟩⟩

private def padNone (j : ℕ) : List (Option ℕ) → List (Option ℕ)
  | [] => []
  | xs => List.replicate j none ++ xs

private theorem padNone_zero (xs : List (Option ℕ)) : padNone 0 xs = xs := by
  cases xs <;> rfl

private theorem listOptLe_padNone_nil_left (j : ℕ) (xs : List (Option ℕ)) :
    listOptLe (List.replicate j none ++ xs) (padNone j xs) := by
  cases xs with
  | nil =>
    simp only [List.append_nil, padNone]
    induction j with
    | zero => trivial
    | succ k ih => exact ⟨rfl, ih⟩
  | cons _ _ => exact listOptLe_refl _

private theorem listOptLe_padNone_mono (j : ℕ) {xs ys : List (Option ℕ)} (h : listOptLe xs ys) :
    listOptLe (padNone j xs) (padNone j ys) := by
  cases xs with
  | nil => trivial
  | cons x xr =>
    cases ys with
    | nil =>
      simp only [padNone]
      induction j with
      | zero => exact h
      | succ k ih => exact ⟨rfl, ih⟩
    | cons y yr =>
      simp only [padNone]
      induction j with
      | zero => exact h
      | succ k ih => exact ⟨trivial, ih⟩

private theorem listOptLe_padNone_succ (j : ℕ) (x : Option ℕ) (xs : List (Option ℕ)) :
    listOptLe (padNone (j + 1) xs) (padNone j (x :: xs)) := by
  cases xs with
  | nil => trivial
  | cons y yr =>
    simp only [padNone]
    induction j with
    | zero => exact ⟨trivial, listOptLe_refl _⟩
    | succ k ih => exact ⟨trivial, ih⟩

private theorem listOptMax_replicate_none_some0 : ∀ j : ℕ,
    listOptMax (List.replicate j none ++ [some 0]) = some 0
  | 0 => rfl
  | k + 1 => by simp only [List.replicate_succ, List.cons_append, listOptMax, optMax]; exact listOptMax_replicate_none_some0 k

private theorem map_optScale_replicate_none_some0 (td : ℕ) : ∀ j : ℕ,
    (List.replicate j none ++ [some 0]).map (optScale td) = List.replicate j none ++ [some td]
  | 0 => by simp [optScale, Nat.add_eq]
  | k + 1 => by simp only [List.replicate_succ, List.cons_append, List.map_cons, optScale]; rw [map_optScale_replicate_none_some0 td k]

private theorem listOptLe_replicate_none_append {a b : List (Option ℕ)} (h : listOptLe a b) :
    ∀ j : ℕ, listOptLe (List.replicate j none ++ a) (List.replicate j none ++ b)
  | 0 => h
  | k + 1 => ⟨trivial, listOptLe_replicate_none_append h k⟩

private theorem vCloseGo_idemp : ∀ (w : ℕ) (pref : Option ℕ) (d t : List (Option ℕ)),
    vCloseGo w pref (vCloseGo w pref d t).1 (vCloseGo w pref d t).2 = vCloseGo w pref d t
  | 0, _, _, _ => rfl
  | w' + 1, pref, d, t => by
    have h1 : optMax pref (optMax pref (t.headD none)) = optMax pref (t.headD none) := by
      cases pref <;> cases t.headD none <;> simp [optMax, fastMax_eq_max]
    have h2 : optMax (optMax (d.headD none) (optMax pref (t.headD none))) (optMax pref (t.headD none)) =
        optMax (d.headD none) (optMax pref (t.headD none)) := by
      cases d.headD none <;> cases optMax pref (t.headD none) <;> simp [optMax, fastMax_eq_max]
    have ih := vCloseGo_idemp w' (optMax pref (t.headD none)) d.tail t.tail
    change (optMax (optMax (d.headD none) (optMax pref (t.headD none))) (optMax pref (optMax pref (t.headD none))) ::
        (vCloseGo w' (optMax pref (optMax pref (t.headD none)))
          (vCloseGo w' (optMax pref (t.headD none)) d.tail t.tail).1
          (vCloseGo w' (optMax pref (t.headD none)) d.tail t.tail).2).1,
      optMax pref (optMax pref (t.headD none)) ::
        (vCloseGo w' (optMax pref (optMax pref (t.headD none)))
          (vCloseGo w' (optMax pref (t.headD none)) d.tail t.tail).1
          (vCloseGo w' (optMax pref (t.headD none)) d.tail t.tail).2).2) =
      (optMax (d.headD none) (optMax pref (t.headD none)) :: (vCloseGo w' (optMax pref (t.headD none)) d.tail t.tail).1,
       optMax pref (t.headD none) :: (vCloseGo w' (optMax pref (t.headD none)) d.tail t.tail).2)
    rw [h1, h2, ih]

private theorem vMulVecsGo_nil_left : ∀ (w : ℕ) (qPref : Option ℕ) (qd qt : List (Option ℕ)),
    vMulVecsGo w none qPref [] [] qd qt = vCloseGo w qPref qd qt
  | 0, _, _, _ => rfl
  | w' + 1, qPref, qd, qt => by
    have ih := vMulVecsGo_nil_left w' (optMax qPref (qt.headD none)) qd.tail qt.tail
    change (optLogAdd none (optMax (qd.headD none) (optMax qPref (qt.headD none))) ::
        (vMulVecsGo w' none (optMax qPref (qt.headD none)) [] [] qd.tail qt.tail).1,
      optLogAdd none (optMax qPref (qt.headD none)) ::
        (vMulVecsGo w' none (optMax qPref (qt.headD none)) [] [] qd.tail qt.tail).2) =
      (optMax (qd.headD none) (optMax qPref (qt.headD none)) :: (vCloseGo w' (optMax qPref (qt.headD none)) qd.tail qt.tail).1,
       optMax qPref (qt.headD none) :: (vCloseGo w' (optMax qPref (qt.headD none)) qd.tail qt.tail).2)
    rw [ih]; rfl

private theorem vCloseGo_replicate_none : ∀ (k w : ℕ) (ds ts : List (Option ℕ)),
    vCloseGo (k + w) none (List.replicate k none ++ ds) (List.replicate k none ++ ts) =
    (List.replicate k none ++ (vCloseGo w none ds ts).1, List.replicate k none ++ (vCloseGo w none ds ts).2)
  | 0, w, ds, ts => by simp
  | k + 1, w, ds, ts => by
    have hkw : k + 1 + w = (k + w) + 1 := by omega
    rw [hkw, List.replicate_succ, List.cons_append, List.cons_append]
    have ih := vCloseGo_replicate_none k w ds ts
    change (none :: (vCloseGo (k + w) none (List.replicate k none ++ ds) (List.replicate k none ++ ts)).1,
            none :: (vCloseGo (k + w) none (List.replicate k none ++ ds) (List.replicate k none ++ ts)).2) = _
    rw [ih]; rfl

private theorem vMulVecsGo_singleton_left :
    ∀ (j w : ℕ) (d0 : Option ℕ) (ds ts : List (Option ℕ)),
      let r := vCloseGo w none ds ts
      vMulVecsGo (j + 1 + w) none none (List.replicate j none ++ [d0]) []
        (List.replicate (j + 1) none ++ r.1) (List.replicate (j + 1) none ++ r.2) =
      (List.replicate j none ++ (d0 :: r.1), List.replicate j none ++ (none :: r.2))
  | 0, w, d0, ds, ts => by
    have hw : 0 + 1 + w = w + 1 := by omega
    rw [hw]
    have h1 : optMax d0 none = d0 := by cases d0 <;> rfl
    have h2 : optLogAdd d0 none = d0 := by cases d0 <;> rfl
    change (optLogAdd (optMax d0 none) none ::
        (vMulVecsGo w none none [] [] (vCloseGo w none ds ts).1 (vCloseGo w none ds ts).2).1,
      none ::
        (vMulVecsGo w none none [] [] (vCloseGo w none ds ts).1 (vCloseGo w none ds ts).2).2) =
      (d0 :: (vCloseGo w none ds ts).1, none :: (vCloseGo w none ds ts).2)
    rw [h1, h2, vMulVecsGo_nil_left, vCloseGo_idemp]
  | j + 1, w, d0, ds, ts => by
    have hw : j + 1 + 1 + w = (j + 1 + w) + 1 := by omega
    rw [hw]
    have ih := vMulVecsGo_singleton_left j w d0 ds ts
    change (none :: (vMulVecsGo (j + 1 + w) none none (List.replicate j none ++ [d0]) []
        (List.replicate (j + 1) none ++ (vCloseGo w none ds ts).1)
        (List.replicate (j + 1) none ++ (vCloseGo w none ds ts).2)).1,
      none :: (vMulVecsGo (j + 1 + w) none none (List.replicate j none ++ [d0]) []
        (List.replicate (j + 1) none ++ (vCloseGo w none ds ts).1)
        (List.replicate (j + 1) none ++ (vCloseGo w none ds ts).2)).2) = _
    rw [ih]; rfl

private theorem listOptZipAdd_singleton_padNone (j : ℕ) (d0 : Option ℕ) (ds : List (Option ℕ)) :
    listOptZipAdd (List.replicate j none ++ [d0]) (padNone (j + 1) ds) =
    List.replicate j none ++ (d0 :: ds) := by
  cases ds with
  | nil =>
    simp only [padNone]
    induction j with
    | zero => simp [listOptZipAdd]
    | succ k _ => simp [List.replicate_succ, listOptZipAdd]
  | cons y yr =>
    simp only [padNone]
    induction j with
    | zero =>
      change optLogAdd d0 none :: listOptZipAdd [] (y :: yr) = d0 :: y :: yr
      have h : optLogAdd d0 none = d0 := by cases d0 <;> rfl
      rw [h]; rfl
    | succ k ih =>
      change none :: listOptZipAdd (List.replicate k none ++ [d0]) (List.replicate (k + 1) none ++ y :: yr) =
        none :: (List.replicate k none ++ d0 :: y :: yr)
      rw [ih]

private theorem vCloseGo_prefix_mono :
    ∀ (k n : ℕ) {p1 p2 : Option ℕ} {d1 d2 t1 t2 : List (Option ℕ)},
      optLe p1 p2 → listOptLe d1 d2 → listOptLe t1 t2 →
      listOptLe (vCloseGo k p1 d1 t1).1 (vCloseGo (k + n) p2 d2 t2).1 ∧
      listOptLe (vCloseGo k p1 d1 t1).2 (vCloseGo (k + n) p2 d2 t2).2
  | 0, _, _, _, _, _, _, _, _, _, _ => ⟨trivial, trivial⟩
  | k' + 1, n, p1, p2, d1, d2, t1, t2, hp, hd, ht => by
    have hk : k' + 1 + n = (k' + n) + 1 := by omega
    rw [hk]
    have hp' := optMax_mono hp (listOptLe_headD ht)
    have ih := vCloseGo_prefix_mono k' n hp' (listOptLe_tail hd) (listOptLe_tail ht)
    exact ⟨⟨optMax_mono (listOptLe_headD hd) hp', ih.1⟩, ⟨hp', ih.2⟩⟩

private theorem vCloseGo_cons_ge (w : ℕ) (d0 t0 : Option ℕ) (dr tr : List (Option ℕ)) :
    listOptLe (d0 :: (vCloseGo w none dr tr).1) (vCloseGo (w + 1) none (d0 :: dr) (t0 :: tr)).1 ∧
    listOptLe (none :: (vCloseGo w none dr tr).2) (vCloseGo (w + 1) none (d0 :: dr) (t0 :: tr)).2 := by
  have hm := vCloseGo_mono w (p1 := none) (p2 := t0) trivial (listOptLe_refl dr) (listOptLe_refl tr)
  exact ⟨⟨optLe_optMax_left _ _, hm.1⟩, ⟨trivial, hm.2⟩⟩

private theorem padNone_vCloseTails_tailClosed (W j : ℕ) (hj : j < W) (ds ts : List (Option ℕ)) :
    TailClosed W none (padNone j (vCloseTails (W - j) ds ts).1) (padNone j (vCloseTails (W - j) ds ts).2) := by
  unfold vCloseTails
  cases ts with
  | nil => exact tailClosed_nil_tails W _
  | cons t0 tr =>
    have hne : (vCloseGo (W - j) none ds (t0 :: tr)).1 ≠ [] ∧ (vCloseGo (W - j) none ds (t0 :: tr)).2 ≠ [] := by
      cases h : W - j with
      | zero => omega
      | succ w' => simp [vCloseGo]
    have h1 : padNone j (vCloseGo (W - j) none ds (t0 :: tr)).1 =
        List.replicate j none ++ (vCloseGo (W - j) none ds (t0 :: tr)).1 := by
      cases h : (vCloseGo (W - j) none ds (t0 :: tr)).1 with
      | nil => exact absurd h hne.1
      | cons _ _ => rfl
    have h2 : padNone j (vCloseGo (W - j) none ds (t0 :: tr)).2 =
        List.replicate j none ++ (vCloseGo (W - j) none ds (t0 :: tr)).2 := by
      cases h : (vCloseGo (W - j) none ds (t0 :: tr)).2 with
      | nil => exact absurd h hne.2
      | cons _ _ => rfl
    rw [h1, h2]
    have hW : W = j + (W - j) := by omega
    have hrep := vCloseGo_replicate_none j (W - j) ds (t0 :: tr)
    have htc := vCloseGo_tailClosed (j + (W - j)) none (List.replicate j none ++ ds) (List.replicate j none ++ (t0 :: tr))
    rw [hrep] at htc
    rw [← hW] at htc
    exact htc

/-- O(1) per-monomial cap for `Pol.substMon Pol.self 0 a`: preserves `degs`/`tails` with zero degree growth! -/
def vSubstMonSelfCap (w : ℕ) (ds ts : List (Option ℕ)) : VecLogSummary :=
  let W := Nat.add w 1
  let ed := optVal (optMax (listOptMax ds) (listOptMax ts))
  let ebPow := (lPowerCap ⟨0, W, 0, 1, 1⟩ ed).eb
  let ebStep := Nat.add (fastMax ebPow 11) 1
  let ebOut := Nat.add (fastSize w) ebStep
  let dt := vCloseTails W ds ts
  ⟨ebOut, W, dt.1, dt.2, fastMax (Nat.mul 2 W) 256, 3⟩

private theorem vec_substMon_self_aux (W ed : ℕ) :
    ∀ (a : Monomial) (j : ℕ) (ds ts : List (Option ℕ)),
      j + a.length + 1 ≤ W →
      (∀ e ∈ a, e.deg ≤ 2 ^ ed) →
      VecMonoShape a ds ts →
      let dt := vCloseTails (W - j) ds ts
      VecListLe (Pol.substMon Pol.self j a).tiers
        (a.length * 2 ^ Nat.add (fastMax (lPowerCap ⟨0, W, 0, 1, 1⟩ ed).eb 11) 1)
        W (padNone j dt.1) (padNone j dt.2) (fastMax (Nat.mul 2 W) 256) 3 := by
  set ebPow := (lPowerCap ⟨0, W, 0, 1, 1⟩ ed).eb
  set ebStep := Nat.add (fastMax ebPow 11) 1
  set cnt := fastMax (Nat.mul 2 W) 256
  have hstep : 2 ^ ebPow + 1244 ≤ 2 ^ ebStep := two_pow_add_1244_le ebPow
  have hcnt256 : 256 ≤ cnt := le_fastMax_right _ _
  have h10 : (1 : Factor).bits = 0 := by decide
  have hone : ∀ (k : ℕ) (D T : List (Option ℕ)), VecListLe (Pol.one 1 []).tiers (k * 2 ^ ebStep) W D T cnt 3 := by
    intro k D T; refine ⟨by simp [Pol.tiers, Pol.one], fun s hs => ?_⟩
    simp only [Pol.tiers, Pol.one, List.mem_singleton] at hs; subst hs
    exact ⟨by simp [h10], factor_one_lead_lt, by simp, fun _ h => by cases h⟩
  intro a; induction a with
  | nil => intro j ds ts _ _ _; exact hone 0 _ _
  | cons p pr ih =>
    intro j ds ts hW ha hshape
    have hjW_lt : j < W := by simp at hW; omega
    cases pr with
    | nil =>
      simp only [Pol.substMon]
      split
      · exact hone 1 _ _
      · rename_i hne0
        cases hts : ts with
        | nil => rw [hts] at hshape; change p = 0 at hshape; subst hshape; exact absurd power_zero_deg_eq hne0
        | cons t0 tr =>
          rw [hts] at hshape
          cases t0 with
          | none => change p = 0 at hshape; subst hshape; exact absurd power_zero_deg_eq hne0
          | some td =>
            have hjW : j + 1 ≤ W := by simp at hW; omega
            have hSelfLog : LogPolLe (Pol.self j).2 ⟨0, W, 0, 1, 1⟩ := by
              have h0 := (VecLogPolLe.of_self_snd j).toLogPolLe
              have hmax0 : (vSelf2Summary j).maxEd = 0 := by
                unfold VecLogSummary.maxEd vSelf2Summary
                rw [listOptMax_replicate_none_some0]; rfl
              exact ⟨h0.1.mono (le_refl _) hjW (by simp [VecLogSummary.toLogSummary, hmax0]) (le_refl _) (le_refl _), h0.2⟩
            have hLog := hSelfLog.of_power_log (ha p (List.mem_cons_self ..))
            have hVec := (VecLogPolLe.of_self_snd j).of_power_log hshape
            refine ⟨hLog.1.1, fun s hs => ?_⟩
            let ⟨hfb, hml, _⟩ := hLog.1.2 s hs
            have hcnt : fastMax (fastMax 1 (Nat.mul 2 W)) 256 = cnt := by
              dsimp only [cnt]; rw [fastMax_eq_max, fastMax_eq_max, fastMax_eq_max]; omega
            change s.factor.bits ≤ 2 ^ ebPow at hfb
            refine ⟨by simp only [List.length_singleton, Nat.one_mul]; omega,
              hLog.2 s hs, by rw [← hcnt]; exact hml, fun m hm => ?_⟩
            have hm0 := (hVec.2 s hs).2.2.2 m hm
            rw [vPowerCap_eq_raw] at hm0
            have hmapT := map_optScale_replicate_none_some0 td j
            have hshape_m : VecMonoShape m
                (vCloseGo (j + 1) none [] (List.replicate j none ++ [some td])).1
                (vCloseGo (j + 1) none [] (List.replicate j none ++ [some td])).2 := by
              have hneR : List.replicate j none ++ [some td] ≠ [] := by simp
              unfold vSelf2Summary vCloseTails at hm0
              rw [List.map_nil, hmapT] at hm0
              cases hRep : List.replicate j none ++ [some td] with
              | nil => exact absurd hRep hneR
              | cons _ _ => rw [hRep] at hm0; exact hm0.2
            have hWsplit : j + (W - j) = (j + 1) + (W - (j + 1)) := by omega
            have htl : listOptLe (List.replicate j none ++ [some td]) (List.replicate j none ++ (some td :: tr)) :=
              listOptLe_replicate_none_append (a := [some td]) (b := some td :: tr) ⟨le_refl _, trivial⟩ j
            have hle := vCloseGo_prefix_mono (j + 1) (W - (j + 1))
              (p1 := none) (p2 := none) (d1 := []) (d2 := List.replicate j none ++ ds) trivial trivial htl
            rw [← hWsplit, vCloseGo_replicate_none] at hle
            have hne1 : (vCloseGo (W - j) none ds (some td :: tr)).1 ≠ [] := by
              cases h : W - j with | zero => omega | succ _ => simp [vCloseGo]
            have hne2 : (vCloseGo (W - j) none ds (some td :: tr)).2 ≠ [] := by
              cases h : W - j with | zero => omega | succ _ => simp [vCloseGo]
            have hp1 : padNone j (vCloseTails (W - j) ds (some td :: tr)).1 =
                List.replicate j none ++ (vCloseGo (W - j) none ds (some td :: tr)).1 := by
              unfold vCloseTails; cases h : (vCloseGo (W - j) none ds (some td :: tr)).1 with
              | nil => exact absurd h hne1 | cons _ _ => rfl
            have hp2 : padNone j (vCloseTails (W - j) ds (some td :: tr)).2 =
                List.replicate j none ++ (vCloseGo (W - j) none ds (some td :: tr)).2 := by
              unfold vCloseTails; cases h : (vCloseGo (W - j) none ds (some td :: tr)).2 with
              | nil => exact absurd h hne2 | cons _ _ => rfl
            rw [hp1, hp2]
            exact ⟨le_trans hm0.1 hjW, hshape_m.mono hle.1 hle.2⟩
    | cons q qr =>
      have hW' : j + 1 + (q :: qr).length + 1 ≤ W := by simp at hW ⊢; omega
      have hrec := ih (j + 1) ds.tail ts.tail hW' (fun e he => ha e (List.mem_cons_of_mem p he)) hshape.2
      have hStepLift : ∀ (m : Monomial),
          VecMonoLe m W (padNone (j + 1) (vCloseTails (W - (j + 1)) ds.tail ts.tail).1)
            (padNone (j + 1) (vCloseTails (W - (j + 1)) ds.tail ts.tail).2) →
          VecMonoLe m W (padNone j (vCloseTails (W - j) ds ts).1)
            (padNone j (vCloseTails (W - j) ds ts).2) := by
        intro m hm
        cases ts with
        | nil =>
          simp only [List.tail_nil, vCloseTails] at hm ⊢
          cases ds with
          | nil => exact hm
          | cons d0 dr => exact hm.mono (le_refl _) (listOptLe_padNone_succ j d0 dr) trivial
        | cons t0 tr =>
          have hj1W : j + 1 < W := by simp at hW; omega
          have hWsub : W - j = (W - (j + 1)) + 1 := by omega
          have hne1 : (vCloseGo (W - j) none ds (t0 :: tr)).1 ≠ [] := by
            rw [hWsub]; simp [vCloseGo]
          have hne2 : (vCloseGo (W - j) none ds (t0 :: tr)).2 ≠ [] := by
            rw [hWsub]; simp [vCloseGo]
          have hp1 : padNone j (vCloseTails (W - j) ds (t0 :: tr)).1 =
              List.replicate j none ++ (vCloseGo (W - j) none ds (t0 :: tr)).1 := by
            unfold vCloseTails; cases h : (vCloseGo (W - j) none ds (t0 :: tr)).1 with
            | nil => exact absurd h hne1 | cons _ _ => rfl
          have hp2 : padNone j (vCloseTails (W - j) ds (t0 :: tr)).2 =
              List.replicate j none ++ (vCloseGo (W - j) none ds (t0 :: tr)).2 := by
            unfold vCloseTails; cases h : (vCloseGo (W - j) none ds (t0 :: tr)).2 with
            | nil => exact absurd h hne2 | cons _ _ => rfl
          rw [hp1, hp2]
          cases tr with
          | nil =>
            simp only [List.tail_cons, vCloseTails] at hm
            have hlen_sub : m.length ≤ j + (W - j) := by have := hm.1; omega
            have hshape_tk := VecMonoShape.of_take hlen_sub hm.2
            have hd_tk : listOptLe ((padNone (j + 1) ds.tail).take (j + (W - j)))
                (List.replicate j none ++ (vCloseGo (W - j) none ds [t0]).1) := by
              have h1 : listOptLe (padNone (j + 1) ds.tail) (List.replicate j none ++ ds) := by
                cases ds with
                | nil => trivial
                | cons d0 dr => exact listOptLe_padNone_succ j d0 dr
              have h2 : listOptLe ((padNone (j + 1) ds.tail).take (j + (W - j)))
                  ((List.replicate j none ++ ds).take (j + (W - j))) := by
                have aux : ∀ (n : ℕ) (x y : List (Option ℕ)), listOptLe x y → listOptLe (x.take n) (y.take n) := by
                  intro n; induction n with
                  | zero => intro _ _ _; trivial
                  | succ n' ihn =>
                    intro x y hxy; cases x with
                    | nil => trivial
                    | cons _ _ => cases y with
                      | nil => exact ⟨hxy.1, by simpa using ihn _ [] hxy.2⟩
                      | cons _ _ => exact ⟨hxy.1, ihn _ _ hxy.2⟩
                exact aux _ _ _ h1
              have h3 := vCloseGo_le_degs (j + (W - j)) none (List.replicate j none ++ ds) (List.replicate j none ++ [t0])
              rw [vCloseGo_replicate_none] at h3
              exact listOptLe_trans h2 h3
            exact ⟨hm.1, hshape_tk.mono hd_tk (by simp [padNone, listOptLe])⟩
          | cons t1 tr' =>
            simp only [List.tail_cons, vCloseTails] at hm
            have hcg := vCloseGo_cons_ge (W - (j + 1)) (ds.headD none) t0 ds.tail (t1 :: tr')
            have hcons_eq : vCloseGo (W - (j + 1) + 1) none (ds.headD none :: ds.tail) (t0 :: t1 :: tr') =
                vCloseGo (W - j) none ds (t0 :: t1 :: tr') := by
              rw [← hWsub]
              cases ds with
              | nil => rw [hWsub]; rfl
              | cons _ _ => rfl
            rw [hcons_eq] at hcg
            have h1 : listOptLe (padNone (j + 1) (vCloseGo (W - (j + 1)) none ds.tail (t1 :: tr')).1)
                (List.replicate j none ++ (vCloseGo (W - j) none ds (t0 :: t1 :: tr')).1) := by
              exact listOptLe_trans (listOptLe_padNone_succ j (ds.headD none) _) (by
                have := listOptLe_padNone_mono j hcg.1
                cases h : (vCloseGo (W - j) none ds (t0 :: t1 :: tr')).1 with
                | nil => exact absurd h hne1
                | cons _ _ => rw [h] at this; exact this)
            have h2 : listOptLe (padNone (j + 1) (vCloseGo (W - (j + 1)) none ds.tail (t1 :: tr')).2)
                (List.replicate j none ++ (vCloseGo (W - j) none ds (t0 :: t1 :: tr')).2) := by
              exact listOptLe_trans (listOptLe_padNone_succ j none _) (by
                have := listOptLe_padNone_mono j hcg.2
                cases h : (vCloseGo (W - j) none ds (t0 :: t1 :: tr')).2 with
                | nil => exact absurd h hne2
                | cons _ _ => rw [h] at this; exact this)
            exact hm.mono (le_refl _) h1 h2
      simp only [Pol.substMon]
      split
      · refine ⟨hrec.1, fun s hs => ?_⟩
        let ⟨hb, hld, hl, hm⟩ := hrec.2 s hs
        have hle : (q :: qr).length * 2 ^ ebStep ≤ (p :: q :: qr).length * 2 ^ ebStep :=
          Nat.mul_le_mul_right _ (by simp)
        exact ⟨le_trans hb hle, hld, hl, fun m hms => hStepLift m (hm m hms)⟩
      · rename_i hne0
        cases hds : ds with
        | nil => rw [hds] at hshape; have hp0 : p = 0 := hshape.1; subst hp0; exact absurd power_zero_deg_eq hne0
        | cons d0 dr =>
          rw [hds] at hshape
          cases d0 with
          | none => have hp0 : p = 0 := hshape.1; subst hp0; exact absurd power_zero_deg_eq hne0
          | some pd =>
            have hj2W : j + 2 ≤ W := by simp at hW; omega
            have hSelfLog : LogPolLe (Pol.self j).1 ⟨0, W, 0, 1, 1⟩ := by
              have h0 := (VecLogPolLe.of_self_fst j).toLogPolLe
              have hmax0 : (vSelf1Summary j).maxEd = 0 := by
                unfold VecLogSummary.maxEd vSelf1Summary
                rw [listOptMax_replicate_none_some0]; rfl
              exact ⟨h0.1.mono (le_refl _) hj2W (by simp [VecLogSummary.toLogSummary, hmax0]) (le_refl _) (le_refl _), h0.2⟩
            have hLog := hSelfLog.of_power_log (ha p (List.mem_cons_self ..))
            have hVec := (VecLogPolLe.of_self_fst j).of_power_log hshape.1
            have hP_list : VecListLe ((Pol.self j).1.power p).tiers (2 ^ ebPow) W
                (List.replicate j none ++ [some pd]) [] cnt 3 := by
              have hcnt : fastMax (fastMax 1 (Nat.mul 2 W)) 256 = cnt := by
                dsimp only [cnt]; rw [fastMax_eq_max, fastMax_eq_max, fastMax_eq_max]; omega
              have hmapD := map_optScale_replicate_none_some0 pd j
              refine ⟨hLog.1.1, fun s hs => ?_⟩
              let ⟨hfb, hml, _⟩ := hLog.1.2 s hs
              refine ⟨hfb, hLog.2 s hs, by rw [← hcnt]; exact hml, fun m hm => ?_⟩
              have hm0 := (hVec.2 s hs).2.2.2 m hm
              rw [vPowerCap_eq_raw] at hm0
              have hm0' : VecMonoLe m (j + 2) (List.replicate j none ++ [some pd]) [] := by
                simpa [vSelf1Summary, vCloseTails, hmapD] using hm0
              exact hm0'.mono hj2W (listOptLe_refl _) trivial
            rw [hds] at hrec; dsimp only [List.tail_cons] at hrec
            have hmul := vecListLe_mul_linear hP_list hrec
              (padNone_vCloseTails_tailClosed W j hjW_lt (some pd :: dr) ts) hcnt256
              fun u v hu hv => by
                have hadd := vecMonoLe_join_add hu hv
                have hwEq : fastMax W W = W := by simp [fastMax_eq_max]
                rw [hwEq] at hadd
                cases hts : ts with
                | nil =>
                  rw [hts] at hv hadd
                  simp only [List.tail_nil, vCloseTails, vMulVecs] at hadd ⊢
                  change VecMonoLe (join (· + ·) u v) W
                    (listOptZipAdd (List.replicate j none ++ [some pd]) (padNone (j + 1) dr)) [] at hadd
                  rw [listOptZipAdd_singleton_padNone] at hadd
                  exact hadd
                | cons t0 tr =>
                  rw [hts] at hv hadd
                  have hWsub : W - j = (W - (j + 1)) + 1 := by omega
                  have hne1 : (vCloseGo (W - j) none (some pd :: dr) (t0 :: tr)).1 ≠ [] := by
                    rw [hWsub]; simp [vCloseGo]
                  have hne2 : (vCloseGo (W - j) none (some pd :: dr) (t0 :: tr)).2 ≠ [] := by
                    rw [hWsub]; simp [vCloseGo]
                  have hp1 : padNone j (vCloseTails (W - j) (some pd :: dr) (t0 :: tr)).1 =
                      List.replicate j none ++ (vCloseGo (W - j) none (some pd :: dr) (t0 :: tr)).1 := by
                    unfold vCloseTails; cases h : (vCloseGo (W - j) none (some pd :: dr) (t0 :: tr)).1 with
                    | nil => exact absurd h hne1 | cons _ _ => rfl
                  have hp2 : padNone j (vCloseTails (W - j) (some pd :: dr) (t0 :: tr)).2 =
                      List.replicate j none ++ (vCloseGo (W - j) none (some pd :: dr) (t0 :: tr)).2 := by
                    unfold vCloseTails; cases h : (vCloseGo (W - j) none (some pd :: dr) (t0 :: tr)).2 with
                    | nil => exact absurd h hne2 | cons _ _ => rfl
                  rw [hp1, hp2]
                  cases tr with
                  | nil =>
                    simp only [List.tail_cons, vCloseTails, vMulVecs] at hadd
                    change VecMonoLe (join (· + ·) u v) W
                      (listOptZipAdd (List.replicate j none ++ [some pd]) (padNone (j + 1) dr)) [] at hadd
                    rw [listOptZipAdd_singleton_padNone] at hadd
                    have htk := VecMonoShape.of_take (w := j + (W - j)) (by have := hadd.1; omega) hadd.2
                    have hle := vCloseGo_le_degs (j + (W - j)) none
                      (List.replicate j none ++ (some pd :: dr)) (List.replicate j none ++ [t0])
                    rw [vCloseGo_replicate_none] at hle
                    exact ⟨hadd.1, htk.mono hle (by simp [listOptLe])⟩
                  | cons t1 tr' =>
                    have hW1 : W = j + 1 + (W - (j + 1)) := by omega
                    have hne1' : (vCloseGo (W - (j + 1)) none dr (t1 :: tr')).1 ≠ [] := by
                      cases h : W - (j + 1) with | zero => omega | succ _ => simp [vCloseGo]
                    have hne2' : (vCloseGo (W - (j + 1)) none dr (t1 :: tr')).2 ≠ [] := by
                      cases h : W - (j + 1) with | zero => omega | succ _ => simp [vCloseGo]
                    have hq1 : padNone (j + 1) (vCloseTails (W - (j + 1)) dr (t1 :: tr')).1 =
                        List.replicate (j + 1) none ++ (vCloseGo (W - (j + 1)) none dr (t1 :: tr')).1 := by
                      unfold vCloseTails; cases h : (vCloseGo (W - (j + 1)) none dr (t1 :: tr')).1 with
                      | nil => exact absurd h hne1' | cons _ _ => rfl
                    have hq2 : padNone (j + 1) (vCloseTails (W - (j + 1)) dr (t1 :: tr')).2 =
                        List.replicate (j + 1) none ++ (vCloseGo (W - (j + 1)) none dr (t1 :: tr')).2 := by
                      unfold vCloseTails; cases h : (vCloseGo (W - (j + 1)) none dr (t1 :: tr')).2 with
                      | nil => exact absurd h hne2' | cons _ _ => rfl
                    simp only [List.tail_cons] at hadd
                    rw [hq1, hq2] at hadd
                    have hmv : vMulVecs W (List.replicate j none ++ [some pd]) []
                        (List.replicate (j + 1) none ++ (vCloseGo (W - (j + 1)) none dr (t1 :: tr')).1)
                        (List.replicate (j + 1) none ++ (vCloseGo (W - (j + 1)) none dr (t1 :: tr')).2) =
                        (List.replicate j none ++ (some pd :: (vCloseGo (W - (j + 1)) none dr (t1 :: tr')).1),
                         List.replicate j none ++ (none :: (vCloseGo (W - (j + 1)) none dr (t1 :: tr')).2)) := by
                      have hneT' : List.replicate (j + 1) none ++ (vCloseGo (W - (j + 1)) none dr (t1 :: tr')).2 ≠ [] := by
                        simp
                      have hmv0 : vMulVecs W (List.replicate j none ++ [some pd]) []
                          (List.replicate (j + 1) none ++ (vCloseGo (W - (j + 1)) none dr (t1 :: tr')).1)
                          (List.replicate (j + 1) none ++ (vCloseGo (W - (j + 1)) none dr (t1 :: tr')).2) =
                          vMulVecsGo W none none (List.replicate j none ++ [some pd]) []
                            (List.replicate (j + 1) none ++ (vCloseGo (W - (j + 1)) none dr (t1 :: tr')).1)
                            (List.replicate (j + 1) none ++ (vCloseGo (W - (j + 1)) none dr (t1 :: tr')).2) := by
                        unfold vMulVecs
                        cases hT' : List.replicate (j + 1) none ++ (vCloseGo (W - (j + 1)) none dr (t1 :: tr')).2 with
                        | nil => exact absurd hT' hneT'
                        | cons _ _ => rfl
                      rw [hmv0]
                      have hstep' := vMulVecsGo_singleton_left j (W - (j + 1)) (some pd) dr (t1 :: tr')
                      rw [← hW1] at hstep'
                      exact hstep'
                    rw [hmv] at hadd
                    have hcg := vCloseGo_cons_ge (W - (j + 1)) (some pd) t0 dr (t1 :: tr')
                    rw [← hWsub] at hcg
                    have hle1 : listOptLe (List.replicate j none ++ (some pd :: (vCloseGo (W - (j + 1)) none dr (t1 :: tr')).1))
                        (List.replicate j none ++ (vCloseGo (W - j) none (some pd :: dr) (t0 :: t1 :: tr')).1) :=
                      listOptLe_replicate_none_append hcg.1 j
                    have hle2 : listOptLe (List.replicate j none ++ (none :: (vCloseGo (W - (j + 1)) none dr (t1 :: tr')).2))
                        (List.replicate j none ++ (vCloseGo (W - j) none (some pd :: dr) (t0 :: t1 :: tr')).2) :=
                      listOptLe_replicate_none_append hcg.2 j
                    exact hadd.mono (le_refl _) hle1 hle2
            refine ⟨hmul.1, fun s hs => ?_⟩
            let ⟨hb, hld, hl, hm⟩ := hmul.2 s hs
            change s.factor.bits ≤ 2 ^ ebPow + (q :: qr).length * 2 ^ ebStep + 1244 at hb
            have hlen : (p :: q :: qr).length * 2 ^ ebStep = (q :: qr).length * 2 ^ ebStep + 2 ^ ebStep := by
              simp only [List.length_cons]; ring
            exact ⟨by rw [hlen]; omega, hld, hl, hm⟩

theorem VecLogPolLe.of_substMon_self {a : Monomial} {w : ℕ} {ds ts : List (Option ℕ)}
    (hlen : a.length ≤ w) (hshape : VecMonoShape a ds ts) :
    VecLogPolLe (Pol.substMon Pol.self 0 a) (vSubstMonSelfCap w ds ts) := by
  have haux := vec_substMon_self_aux (Nat.add w 1) (optVal (optMax (listOptMax ds) (listOptMax ts)))
    a 0 ds ts (by simp only [Nat.add_eq]; omega) (vecMonoShape_all_le hshape) hshape
  simp only [Nat.sub_zero, padNone_zero] at haux
  have hpow : a.length * 2 ^ Nat.add (fastMax (lPowerCap ⟨0, Nat.add w 1, 0, 1, 1⟩
        (optVal (optMax (listOptMax ds) (listOptMax ts)))).eb 11) 1 ≤
      2 ^ (vSubstMonSelfCap w ds ts).eb :=
    le_trans (Nat.mul_le_mul_right _ hlen) (nat_mul_two_pow_le_fast w _)
  exact ⟨haux.1, fun s hs => let ⟨hb, hld, hl, hm⟩ := haux.2 s hs; ⟨le_trans hb hpow, hld, hl, hm⟩⟩

/-- Direct O(1) cap for `P.subst Pol.self` (3,000× faster than `vSubstCap s (vSelfEntries s.width)`
and preserves per-variable `degs`/`tails` with zero degree growth!). -/
def vSubstSelfCap (s : VecLogSummary) : VecLogSummary :=
  let sm := vSubstMonSelfCap s.width s.degs s.tails
  let sl := vLargestCap sm s.count
  let st := vMulCap ⟨s.eb, 0, [], [], 0, 1⟩ sl
  ⟨sumBitsExp st.eb (Nat.mul s.tiers st.tiers), st.width, st.degs, st.tails, fastMax st.count 256, 3⟩

theorem VecLogPolLe.of_subst_self {P : Pol} {s : VecLogSummary} (hP : VecLogPolLe P s) :
    VecLogPolLe (P.subst Pol.self) (vSubstSelfCap s) := by
  unfold Pol.subst; dsimp only; rw [Pol.recall_table]
  let sm := vSubstMonSelfCap s.width s.degs s.tails
  let sl := vLargestCap sm s.count
  let st := vMulCap ⟨s.eb, 0, [], [], 0, 1⟩ sl
  have htier : ∀ t ∈ P.tiers,
      VecLogPolLe (Pol.mul (Pol.one t.factor []) (Pol.largest (t.monos.map (Pol.substMon Pol.self 0)))) st := by
    intro t ht
    let ⟨htb, hld, htl, htm⟩ := hP.2 t ht
    have h1 : VecLogPolLe (Pol.one t.factor []) ⟨s.eb, 0, [], [], 0, 1⟩ :=
      VecLogPolLe.of_one_const hld htb
    have hml : ∀ Q ∈ t.monos.map (Pol.substMon Pol.self 0), VecLogPolLe Q sm := by
      intro Q hQ
      rcases List.mem_map.mp hQ with ⟨a, ha, rfl⟩
      exact VecLogPolLe.of_substMon_self (htm a ha).1 (htm a ha).2
    have hlen : (t.monos.map (Pol.substMon Pol.self 0)).length ≤ s.count := by rw [List.length_map]; exact htl
    exact h1.of_mul (VecLogPolLe.of_largest hml hlen)
  have hl : VecListLe (P.tiers.flatMap fun t =>
      (Pol.mul (Pol.one t.factor []) (Pol.largest (t.monos.map (Pol.substMon Pol.self 0)))).tiers)
      (2 ^ st.eb) st.width st.degs st.tails st.count (Nat.mul s.tiers st.tiers) := by
    refine ⟨?_, fun x hx => ?_⟩
    · have hfl : ∀ (xs : List Tier) (f : Tier → List Tier) (k : ℕ),
          (∀ a ∈ xs, (f a).length ≤ k) → (xs.flatMap f).length ≤ xs.length * k := by
        intro xs f k hf; induction xs with
        | nil => simp
        | cons a r ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have := hf a (List.mem_cons_self ..); have := ih fun b hb => hf b (List.mem_cons_of_mem a hb)
          nlinarith
      simp only [Nat.mul_eq]
      exact le_trans (hfl P.tiers _ st.tiers fun t ht => (htier t ht).1) (Nat.mul_le_mul_right _ hP.1)
    · rcases List.mem_flatMap.mp hx with ⟨t, ht, hxt⟩
      exact (htier t ht).2 x hxt
  exact VecLogPolLe.of_sum (vMulVecs_tailClosed _ _ _ _ _) hl

private theorem substMon_zero_shape (σ : ℕ → Pol × Pol) :
    ∀ (a : Monomial) (j : ℕ), VecMonoShape a [] [] → Pol.substMon σ j a = Pol.one 1 []
  | [], _, _ => rfl
  | [p], j, ha => by
    change p = 0 at ha; subst ha; simp [Pol.substMon]
  | p :: q :: r, j, ha => by
    have hp : p = 0 := ha.1; subst hp
    simp only [Pol.substMon, power_zero_deg_eq, ↓reduceIte]
    exact substMon_zero_shape σ (q :: r) (j + 1) ha.2

private theorem substMon_cons_shift (Q : Pol) (σ : ℕ → Pol × Pol) :
    ∀ (a : Monomial) (j : ℕ), Pol.substMon (Pol.cons Q σ) (j + 1) a = Pol.substMon σ j a
  | [], _ => rfl
  | [p], j => by simp [Pol.substMon, Pol.cons, Pol.consWith]
  | p :: q :: r, j => by
    simp only [Pol.substMon]
    split
    · exact substMon_cons_shift Q σ (q :: r) (j + 1)
    · have h1 : (Pol.cons Q σ (j + 1)).1 = (σ j).1 := rfl
      rw [h1, substMon_cons_shift Q σ (q :: r) (j + 1)]

/-- Direct O(w) cap for `P.subst (Pol.cons Q Pol.self)` (`PBd.of_over` / `of_ext` / `of_ext_fun`):
substitutes coordinate 0 in 1 step and handles coordinates `1..w-1` in O(1) via `vSubstMonSelfCap`! -/
def vSubstConsSelfCap (s1 s2 : VecLogSummary) : VecLogSummary :=
  let sRest := match s1.degs, s1.tails with
    | [], [] => vOneUnit
    | ds, ts => vSubstMonSelfCap (s1.width - 1) ds.tail ts.tail
  let withD := match s1.degs with
    | [] => sRest
    | none :: _ => sRest
    | some d0 :: _ => vMulCapKeepTiers (vPowerCap s2 d0) sRest
  let sm := match s1.tails with
    | [] => withD
    | none :: _ => withD
    | some t0 :: _ => VecLogSummary.max withD (vPowerCap (vAddCap s2 (vSelf2Summary 0)) t0)
  let sl := vLargestCap sm s1.count
  let st := vMulCap ⟨s1.eb, 0, [], [], 0, 1⟩ sl
  ⟨sumBitsExp st.eb (Nat.mul s1.tiers st.tiers), st.width, st.degs, st.tails, fastMax st.count 256, 3⟩

theorem VecLogPolLe.of_subst_cons_self {P Q : Pol} {s1 s2 : VecLogSummary}
    (hP : VecLogPolLe P s1) (hQ : VecLogPolLe Q s2) :
    VecLogPolLe (P.subst (Pol.cons Q Pol.self)) (vSubstConsSelfCap s1 s2) := by
  unfold Pol.subst; dsimp only; rw [Pol.recall_table]
  let sRest := match s1.degs, s1.tails with
    | [], [] => vOneUnit
    | ds, ts => vSubstMonSelfCap (s1.width - 1) ds.tail ts.tail
  let withD := match s1.degs with
    | [] => sRest
    | none :: _ => sRest
    | some d0 :: _ => vMulCapKeepTiers (vPowerCap s2 d0) sRest
  let sm := match s1.tails with
    | [] => withD
    | none :: _ => withD
    | some t0 :: _ => VecLogSummary.max withD (vPowerCap (vAddCap s2 (vSelf2Summary 0)) t0)
  let sl := vLargestCap sm s1.count
  let st := vMulCap ⟨s1.eb, 0, [], [], 0, 1⟩ sl
  have hLiftRest : ∀ {R : Pol}, VecLogPolLe R sRest → VecLogPolLe R sm := by
    intro R hR
    have hW : VecLogPolLe R withD := by
      dsimp only [withD]
      cases s1.degs with
      | nil => exact hR
      | cons d0 _ =>
        cases d0 with
        | none => exact hR
        | some d0 => exact hR.of_right_mul_keepTiers
    dsimp only [sm]
    cases s1.tails with
    | nil => exact hW
    | cons t0 _ =>
      cases t0 with
      | none => exact hW
      | some _ => exact hW.mono_le (VecLogSummary.le_max_left _ _)
  have honeRest : VecLogPolLe (Pol.one 1 []) sRest := by
    dsimp only [sRest]
    cases s1.degs with
    | nil =>
      cases s1.tails with
      | nil => exact VecLogPolLe.of_one_1_nil
      | cons _ _ => exact VecLogPolLe.of_one_1_nil.mono_le ⟨Nat.zero_le _, Nat.zero_le _, trivial, trivial, Nat.zero_le _, by show 1 ≤ 3; decide⟩
    | cons _ _ => exact VecLogPolLe.of_one_1_nil.mono_le ⟨Nat.zero_le _, Nat.zero_le _, trivial, trivial, Nat.zero_le _, by show 1 ≤ 3; decide⟩
  have hmon : ∀ a : Monomial, VecMonoLe a s1.width s1.degs s1.tails →
      VecLogPolLe (Pol.substMon (Pol.cons Q Pol.self) 0 a) sm := by
    intro a ha
    cases a with
    | nil => exact hLiftRest honeRest
    | cons p pr =>
      cases pr with
      | nil =>
        simp only [Pol.substMon]
        split
        · exact hLiftRest honeRest
        · rename_i hne0
          cases hts : s1.tails with
          | nil =>
            have h0 : p = 0 := by rw [hts] at ha; exact ha.2
            subst h0; exact absurd power_zero_deg_eq hne0
          | cons t0 tr =>
            cases t0 with
            | none =>
              have h0 : p = 0 := by rw [hts] at ha; exact ha.2
              subst h0; exact absurd power_zero_deg_eq hne0
            | some td =>
              have hadd : VecLogPolLe (Pol.cons Q Pol.self 0).2 (vAddCap s2 (vSelf2Summary 0)) :=
                hQ.of_add (VecLogPolLe.of_self_snd 0)
              have hpow := hadd.of_power_log (by rw [hts] at ha; exact ha.2)
              dsimp only [sm]; rw [hts]
              exact hpow.mono_le (VecLogSummary.le_max_right _ _)
      | cons q qr =>
        have hshift : Pol.substMon (Pol.cons Q Pol.self) 1 (q :: qr) = Pol.substMon Pol.self 0 (q :: qr) :=
          substMon_cons_shift Q Pol.self (q :: qr) 0
        have hlen' : (q :: qr).length ≤ s1.width - 1 := by have := ha.1; simp at this ⊢; omega
        have hrecRest : VecLogPolLe (Pol.substMon Pol.self 0 (q :: qr)) sRest := by
          dsimp only [sRest]
          cases hds : s1.degs with
          | nil =>
            cases hts : s1.tails with
            | nil =>
              rw [hds, hts] at ha
              rw [substMon_zero_shape Pol.self (q :: qr) 0 ha.2.2]
              exact VecLogPolLe.of_one_1_nil
            | cons _ _ =>
              rw [hds, hts] at ha
              exact VecLogPolLe.of_substMon_self hlen' ha.2.2
          | cons _ _ =>
            rw [hds] at ha
            exact VecLogPolLe.of_substMon_self hlen' ha.2.2
        simp only [Pol.substMon, hshift]
        split
        · exact hLiftRest hrecRest
        · rename_i hne0
          cases hds : s1.degs with
          | nil =>
            have h0 : p = 0 := by rw [hds] at ha; exact ha.2.1
            subst h0; exact absurd power_zero_deg_eq hne0
          | cons d0 dr =>
            cases d0 with
            | none =>
              have h0 : p = 0 := by rw [hds] at ha; exact ha.2.1
              subst h0; exact absurd power_zero_deg_eq hne0
            | some dd =>
              have hp : VecLogPolLe ((Pol.cons Q Pol.self 0).1.power p) (vPowerCap s2 dd) :=
                hQ.of_power_log (by rw [hds] at ha; exact ha.2.1)
              have hmul : VecLogPolLe (((Pol.cons Q Pol.self 0).1.power p).mul (Pol.substMon Pol.self 0 (q :: qr))) withD := by
                dsimp only [withD]; rw [hds]
                exact hp.of_mul_keepTiers hrecRest
              dsimp only [sm]
              cases s1.tails with
              | nil => exact hmul
              | cons t0 _ => cases t0 with
                | none => exact hmul
                | some _ => exact hmul.mono_le (VecLogSummary.le_max_left _ _)
  have htier : ∀ t ∈ P.tiers,
      VecLogPolLe (Pol.mul (Pol.one t.factor []) (Pol.largest (t.monos.map (Pol.substMon (Pol.cons Q Pol.self) 0)))) st := by
    intro t ht
    let ⟨htb, hld, htl, htm⟩ := hP.2 t ht
    have h1 : VecLogPolLe (Pol.one t.factor []) ⟨s1.eb, 0, [], [], 0, 1⟩ :=
      VecLogPolLe.of_one_const hld htb
    have hml : ∀ R ∈ t.monos.map (Pol.substMon (Pol.cons Q Pol.self) 0), VecLogPolLe R sm := by
      intro R hR
      rcases List.mem_map.mp hR with ⟨a, ha, rfl⟩
      exact hmon a (htm a ha)
    have hlen : (t.monos.map (Pol.substMon (Pol.cons Q Pol.self) 0)).length ≤ s1.count := by rw [List.length_map]; exact htl
    exact h1.of_mul (VecLogPolLe.of_largest hml hlen)
  have hl : VecListLe (P.tiers.flatMap fun t =>
      (Pol.mul (Pol.one t.factor []) (Pol.largest (t.monos.map (Pol.substMon (Pol.cons Q Pol.self) 0)))).tiers)
      (2 ^ st.eb) st.width st.degs st.tails st.count (Nat.mul s1.tiers st.tiers) := by
    refine ⟨?_, fun x hx => ?_⟩
    · have hfl : ∀ (xs : List Tier) (f : Tier → List Tier) (k : ℕ),
          (∀ a ∈ xs, (f a).length ≤ k) → (xs.flatMap f).length ≤ xs.length * k := by
        intro xs f k hf; induction xs with
        | nil => simp
        | cons a r ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have := hf a (List.mem_cons_self ..); have := ih fun b hb => hf b (List.mem_cons_of_mem a hb)
          nlinarith
      simp only [Nat.mul_eq]
      exact le_trans (hfl P.tiers _ st.tiers fun t ht => (htier t ht).1) (Nat.mul_le_mul_right _ hP.1)
    · rcases List.mem_flatMap.mp hx with ⟨t, ht, hxt⟩
      exact (htier t ht).2 x hxt
  exact VecLogPolLe.of_sum (vMulVecs_tailClosed _ _ _ _ _) hl

/-! ## 7. Compositional `VecSubstLe` Lemmas & `VecLogPolPair2Le` -/

theorem VecSubstLe.nil (σ : ℕ → Pol × Pol) : VecSubstLe σ [] := trivial

def vSelfEntriesFrom : ℕ → ℕ → List (VecLogSummary × VecLogSummary)
  | _, 0 => []
  | k, n + 1 => (vSelf1Summary k, vSelf2Summary k) :: vSelfEntriesFrom (k + 1) n

def vSelfEntries (w : ℕ) : List (VecLogSummary × VecLogSummary) := vSelfEntriesFrom 0 w

theorem vSelfEntriesFrom_length : ∀ k n, (vSelfEntriesFrom k n).length = n
  | _, 0 => rfl
  | k, n + 1 => by simp [vSelfEntriesFrom, vSelfEntriesFrom_length (k + 1) n]

theorem vSelfEntries_length (w : ℕ) : (vSelfEntries w).length = w := vSelfEntriesFrom_length 0 w

private theorem vecSubstLe_self_from : ∀ n k, VecSubstLe (fun j => Pol.self (k + j)) (vSelfEntriesFrom k n)
  | 0, _ => trivial
  | n + 1, k => by
    refine ⟨⟨by simpa using VecLogPolLe.of_self_fst k, by simpa using VecLogPolLe.of_self_snd k⟩, ?_⟩
    have heq : (fun j => Pol.self (k + (j + 1))) = (fun j => Pol.self (k + 1 + j)) := by
      funext j; congr 1; omega
    rw [heq]; exact vecSubstLe_self_from n (k + 1)

theorem VecSubstLe.of_self (w : ℕ) : VecSubstLe Pol.self (vSelfEntries w) := by
  have h := vecSubstLe_self_from w 0
  have heq : (fun j => Pol.self (0 + j)) = Pol.self := by funext j; simp
  rw [heq] at h; exact h

theorem VecSubstLe.of_const {P Q : Pol} {sP sQ : VecLogSummary} (w : ℕ)
    (hP : VecLogPolLe P sP) (hQ : VecLogPolLe Q sQ) :
    VecSubstLe (fun _ => (P, Q)) (List.replicate w (sP, sQ)) := by
  induction w with
  | zero => trivial
  | succ n ih => exact ⟨⟨hP, hQ⟩, ih⟩

theorem VecSubstLe.of_cons {P : Pol} {σ : ℕ → Pol × Pol}
    {sP s01 s02 : VecLogSummary} {rest : List (VecLogSummary × VecLogSummary)}
    (hP : VecLogPolLe P sP) (hσ : VecSubstLe σ ((s01, s02) :: rest)) :
    VecSubstLe (Pol.cons P σ) ((sP, vAddCap sP s02) :: (s01, s02) :: rest) :=
  ⟨⟨hP, hP.of_add hσ.1.2⟩, hσ⟩

theorem VecSubstLe.of_cons_take {P : Pol} {σ : ℕ → Pol × Pol}
    {sP s01 s02 : VecLogSummary} {rest : List (VecLogSummary × VecLogSummary)} {w : ℕ}
    (hP : VecLogPolLe P sP) (hσ : VecSubstLe σ ((s01, s02) :: rest)) :
    VecSubstLe (Pol.cons P σ) (((sP, vAddCap sP s02) :: (s01, s02) :: rest).take w) := by
  have hfull := VecSubstLe.of_cons hP hσ
  have htake : ∀ (τ : ℕ → Pol × Pol) (es : List (VecLogSummary × VecLogSummary)) (k : ℕ),
      VecSubstLe τ es → VecSubstLe τ (es.take k) := by
    intro τ es; induction es generalizing τ with
    | nil => intro k _; simp [VecSubstLe]
    | cons e r ih =>
      intro k h
      cases k with
      | zero => trivial
      | succ k' => exact ⟨h.1, ih _ k' h.2⟩
  exact htake _ _ w hfull

theorem VecSubstLe.of_consWith {P : Pol} {S : Thunk Pol} {σ : ℕ → Pol × Pol}
    {sP sS : VecLogSummary} {rest : List (VecLogSummary × VecLogSummary)}
    (hP : VecLogPolLe P sP) (hS : VecLogPolLe S.get sS) (hσ : VecSubstLe σ rest) :
    VecSubstLe (Pol.consWith P S σ) ((sP, sS) :: rest) :=
  ⟨⟨hP, hS⟩, hσ⟩

theorem VecSubstLe.of_shift {σ : ℕ → Pol × Pol} {entries : List (VecLogSummary × VecLogSummary)}
    (h : VecSubstLe σ entries) :
    VecSubstLe (fun j => ((σ j).1.shift, (σ j).2.shift))
      (entries.map fun p => (vShiftCap p.1, vShiftCap p.2)) := by
  induction entries generalizing σ with
  | nil => trivial
  | cons e r ih => exact ⟨⟨h.1.1.of_shift, h.1.2.of_shift⟩, ih h.2⟩

theorem VecSubstLe.of_recall (n : ℕ) {σ : ℕ → Pol × Pol} {entries : List (VecLogSummary × VecLogSummary)}
    (h : VecSubstLe σ entries) :
    VecSubstLe (Pol.recall (Pol.table n σ) σ) entries := by
  rw [Pol.recall_table]; exact h

def vEntriesMaxWidth : List (VecLogSummary × VecLogSummary) → ℕ
  | [] => 0
  | (s1, s2) :: r => fastMax (fastMax s1.width s2.width) (vEntriesMaxWidth r)

theorem VecSubstLe.of_trans {σ τ : ℕ → Pol × Pol}
    {eσ eτ : List (VecLogSummary × VecLogSummary)}
    (hσ : VecSubstLe σ eσ) (hτ : VecSubstLe τ eτ) (hw : vEntriesMaxWidth eσ ≤ eτ.length) :
    VecSubstLe (fun j => ((σ j).1.subst τ, (σ j).2.subst τ))
      (eσ.map fun p => (vSubstCap p.1 eτ, vSubstCap p.2 eτ)) := by
  induction eσ generalizing σ with
  | nil => trivial
  | cons e r ih =>
    rcases e with ⟨s1, s2⟩
    have hw1 : s1.width ≤ eτ.length := le_trans (le_trans (le_fastMax_left _ _) (le_fastMax_left _ _)) hw
    have hw2 : s2.width ≤ eτ.length := le_trans (le_trans (le_fastMax_right _ _) (le_fastMax_left _ _)) hw
    have hwr : vEntriesMaxWidth r ≤ eτ.length := le_trans (le_fastMax_right _ _) hw
    exact ⟨⟨hσ.1.1.of_subst hτ hw1, hσ.1.2.of_subst hτ hw2⟩, ih hσ.2 hwr⟩

theorem VecSubstLe.of_keep {σ : ℕ → Pol × Pol} {entries : List (VecLogSummary × VecLogSummary)}
    (h : VecSubstLe σ entries) : VecSubstLe (QL.Named.keep σ) entries := h

theorem VecSubstLe.of_eq {σ τ : ℕ → Pol × Pol} {entries : List (VecLogSummary × VecLogSummary)}
    (heq : σ = τ) (h : VecSubstLe τ entries) : VecSubstLe σ entries := heq ▸ h

theorem VecLogPolLe.of_keep {P : Pol} {s : VecLogSummary} (h : VecLogPolLe P s) :
    VecLogPolLe (QL.Named.keep P) s := h

theorem VecLogPolLe.of_eq {P Q : Pol} {s : VecLogSummary} (heq : P = Q) (h : VecLogPolLe Q s) :
    VecLogPolLe P s := heq ▸ h

theorem VecLogPolLe.of_proj2_eq {x y : BinaryTree × Pol} {s : VecLogSummary}
    (heq : x = y) (h : VecLogPolLe (proj2_p y) s) : VecLogPolLe (proj2_p x) s := heq ▸ h

/-- Split per-variable pair invariant bounding `x.1.2` by `s1` and `x.2` by `s2`. -/
structure VecLogPolPair2Le (x : (BinaryTree × Pol) × Pol) (s1 s2 : VecLogSummary) : Prop where
  p12 : VecLogPolLe x.1.2 s1
  p2  : VecLogPolLe x.2 s2

theorem VecLogPolPair2Le.p12_proj (x : (BinaryTree × Pol) × Pol) {s1 s2 : VecLogSummary}
    (h : VecLogPolPair2Le x s1 s2) : VecLogPolLe (proj12 x) s1 := h.p12

theorem VecLogPolPair2Le.p2_proj (x : (BinaryTree × Pol) × Pol) {s1 s2 : VecLogSummary}
    (h : VecLogPolPair2Le x s1 s2) : VecLogPolLe (proj2 x) s2 := h.p2

theorem VecLogPolPair2Le.of_eq {x y : (BinaryTree × Pol) × Pol} {s1 s2 : VecLogSummary}
    (heq : x = y) (h : VecLogPolPair2Le y s1 s2) : VecLogPolPair2Le x s1 s2 := heq ▸ h

theorem VecLogPolPair2Le.unary_of_eq {h1 h2 : Pol → (BinaryTree × Pol) × Pol} {s s1 s2 : VecLogSummary}
    (heq : h1 = h2) (hh : ∀ q, VecLogPolLe q s → VecLogPolPair2Le (h2 q) s1 s2) :
    ∀ q, VecLogPolLe q s → VecLogPolPair2Le (h1 q) s1 s2 := heq ▸ hh

theorem VecLogPolPair2Le.of_logPair2 {x : (BinaryTree × Pol) × Pol} {ls1 ls2 : LogSummary}
    (h : LogPolPair2Le x ls1 ls2) :
    VecLogPolPair2Le x (VecLogSummary.ofLogSummary ls1) (VecLogSummary.ofLogSummary ls2) :=
  ⟨VecLogPolLe.of_logPolLe h.p12, VecLogPolLe.of_logPolLe h.p2⟩

theorem VecLogPolPair2Le.toLogPair2 {x : (BinaryTree × Pol) × Pol} {s1 s2 : VecLogSummary}
    (h : VecLogPolPair2Le x s1 s2) :
    LogPolPair2Le x s1.toLogSummary s2.toLogSummary :=
  ⟨h.p12.toLogPolLe, h.p2.toLogPolLe⟩

end QL.MLKEMn256


