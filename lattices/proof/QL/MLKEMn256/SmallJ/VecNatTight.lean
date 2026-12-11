/-
Copyright (c) 2026. All rights reserved.
-/
import QL.MLKEMn256.SmallJ.VecLogTight

/-!
# Per-Variable Exact-`Nat` Summary Bounds (`VecNatPolLe` & `VecNatSubstLe`) for `QL.Pol`

Mirrors `QL.MLKEMn256.SmallJ.VecLogTight` but replaces log-space `eb : ℕ` (`2 ^ eb`) with exact
`bits : ℕ` and `degs, tails : List (Option ℕ)` (`2 ^ d`) with exact `degs, tails : List ℕ`,
where `0` certifies exact exponent `0` (`p = 0`) and `d > 0` certifies `p.deg ≤ d`.

Eliminates all `2 ^ eb` bit-doubling and `2 ^ d` degree-doubling across `add`, `max`, `mul`,
`side`, `sumHead`, `power`, `pow`, `lg`, `subst`, and `flat`/`val_E` readouts.
-/

namespace QL.MLKEMn256

open QL QL.Power QL.Monomial

/-! ## 1. Per-Coordinate Exact-`Nat` Degree Predicate & Lemmas -/

/-- Kernel-fast exact `Nat.size` up to `2^4096` (uses ONLY `Nat.div` by `2^64`, `Nat.beq`, and `fastSize`,
zero `WellFounded.fix`). -/
def fastSizeWideGo : ℕ → ℕ → ℕ
  | 0, n => n.size
  | fuel + 1, n =>
    let q := Nat.div n 18446744073709551616
    cond (Nat.beq q 0) (fastSize n) (Nat.add 64 (fastSizeWideGo fuel q))

def fastSizeWide (n : ℕ) : ℕ := fastSizeWideGo 64 n

private theorem size_le_fastSizeWideGo : ∀ (fuel n : ℕ), n.size ≤ fastSizeWideGo fuel n
  | 0, _ => le_refl _
  | fuel + 1, n => by
    unfold fastSizeWideGo; dsimp only
    cases hq : Nat.beq (Nat.div n 18446744073709551616) 0
    · simp only [Bool.cond_false]
      have hdiv : n / 2 ^ 64 = Nat.div n 18446744073709551616 := rfl
      have ih := size_le_fastSizeWideGo fuel (Nat.div n 18446744073709551616)
      have hlt : n < 2 ^ ((Nat.div n 18446744073709551616).size + 64) := by
        have h1 : Nat.div n 18446744073709551616 < 2 ^ (Nat.div n 18446744073709551616).size :=
          Nat.lt_size_self _
        have h2 : n < (n / 2 ^ 64 + 1) * 2 ^ 64 := by
          have := Nat.div_add_mod n (2 ^ 64)
          have := Nat.mod_lt n (Nat.two_pow_pos 64)
          nlinarith
        have h3 : (n / 2 ^ 64 + 1) * 2 ^ 64 ≤ 2 ^ (Nat.div n 18446744073709551616).size * 2 ^ 64 :=
          Nat.mul_le_mul_right _ (by rw [hdiv]; omega)
        rw [Nat.pow_add]
        exact lt_of_lt_of_le h2 h3
      have hsz : n.size ≤ (Nat.div n 18446744073709551616).size + 64 := Nat.size_le.mpr hlt
      simp only [Nat.add_eq]; omega
    · simp only [Bool.cond_true]
      exact size_le_fastSize n

theorem size_le_fastSizeWide (n : ℕ) : n.size ≤ fastSizeWide n :=
  size_le_fastSizeWideGo 64 n

/-- `natDegLe p d`: `d = 0` certifies exact `p = 0`; `d > 0` certifies `p.deg ≤ d`. -/
def natDegLe (p : Power) (d : ℕ) : Prop :=
  if d = 0 then p = 0 else p.deg ≤ d

theorem natDegLe_zero (d : ℕ) : natDegLe (0 : Power) d := by
  unfold natDegLe
  split
  · rfl
  · change (0 : Power).deg ≤ d; exact Nat.zero_le _

theorem natDegLe_deg_le {p : Power} {d : ℕ} (hp : natDegLe p d) : p.deg ≤ d := by
  unfold natDegLe at hp
  split at hp
  · subst hp; change (0 : Power).deg ≤ _; exact Nat.zero_le _
  · exact hp

theorem natDegLe_mono {p : Power} {a b : ℕ} (hp : natDegLe p a) (hab : a ≤ b) :
    natDegLe p b := by
  unfold natDegLe at hp ⊢
  split at hp
  · subst hp
    split
    · rfl
    · change (0 : Power).deg ≤ b; exact Nat.zero_le _
  · rename_i ha0
    have hb0 : b ≠ 0 := by omega
    rw [if_neg hb0]
    exact le_trans hp hab

theorem natDegLe_max {p q : Power} {a b : ℕ} (hp : natDegLe p a) (hq : natDegLe q b) :
    natDegLe (Max.max p q) (fastMax a b) := by
  by_cases ha : a = 0
  · subst ha
    have hp0 : p = 0 := by simpa [natDegLe] using hp
    subst hp0; rw [power_max_zero_left]
    have hm : fastMax 0 b = b := by rw [fastMax_eq_max]; simp
    rw [hm]; exact hq
  · by_cases hb : b = 0
    · subst hb
      have hq0 : q = 0 := by simpa [natDegLe] using hq
      subst hq0; rw [power_max_zero_right]
      have hm : fastMax a 0 = a := by rw [fastMax_eq_max]; simp
      rw [hm]; exact hp
    · have hm0 : fastMax a b ≠ 0 := by rw [fastMax_eq_max]; omega
      unfold natDegLe; rw [if_neg hm0, fastMax_eq_max]
      refine le_trans (power_deg_max_le p q) (max_le ?_ ?_)
      · exact le_trans (natDegLe_deg_le hp) (le_max_left a b)
      · exact le_trans (natDegLe_deg_le hq) (le_max_right a b)

theorem natDegLe_add {p q : Power} {a b : ℕ} (hp : natDegLe p a) (hq : natDegLe q b) :
    natDegLe (p + q) (Nat.add a b) := by
  by_cases ha : a = 0
  · subst ha
    have hp0 : p = 0 := by simpa [natDegLe] using hp
    subst hp0; rw [power_add_zero_left]; simpa [Nat.add_eq] using hq
  · by_cases hb : b = 0
    · subst hb
      have hq0 : q = 0 := by simpa [natDegLe] using hq
      subst hq0; rw [power_add_zero_right]; simpa [Nat.add_eq] using hp
    · have hab0 : Nat.add a b ≠ 0 := by simp only [Nat.add_eq]; omega
      unfold natDegLe; rw [if_neg hab0, power_deg_add, Nat.add_eq]
      exact Nat.add_le_add (natDegLe_deg_le hp) (natDegLe_deg_le hq)

theorem natDegLe_mul {p : Power} {k d : ℕ} (hp : natDegLe p d) :
    natDegLe (p.times k) (Nat.mul k d) := by
  by_cases hd : d = 0
  · subst hd
    have hp0 : p = 0 := by simpa [natDegLe] using hp
    subst hp0
    have hmul0 : Nat.mul k 0 = 0 := by simp
    rw [hmul0]; unfold natDegLe; simp only [↓reduceIte]
    unfold Power.times; change Power.mk (0 * k) (0 * k) = Power.mk 0 0; simp
  · by_cases hk : k = 0
    · subst hk
      have hmul0 : Nat.mul 0 d = 0 := by simp
      rw [hmul0]; unfold natDegLe; simp only [↓reduceIte]
      unfold Power.times; change Power.mk (p.lin * 0) (p.log * 0) = Power.mk 0 0; simp
    · have hkd0 : Nat.mul k d ≠ 0 := by simp only [Nat.mul_eq]; exact Nat.mul_ne_zero hk hd
      unfold natDegLe; rw [if_neg hkd0]
      have hdeg : (p.times k).deg = p.deg * k := by unfold Power.times Power.deg; ring
      rw [hdeg, Nat.mul_eq]
      exact (Nat.mul_le_mul_right k (natDegLe_deg_le hp)).trans_eq (Nat.mul_comm d k)

theorem natDegLe_scale {z e : Power} {d D : ℕ} (hz : natDegLe z d) (he : e.deg ≤ D) :
    natDegLe (if z.deg = 0 then 0 else z.times e.lin + ⟨0, e.log⟩) (Nat.mul D d) := by
  by_cases hd : d = 0
  · subst hd
    have hz0 : z = 0 := by simpa [natDegLe] using hz
    subst hz0
    simp only [power_zero_deg_eq, ↓reduceIte]
    exact natDegLe_zero _
  · split
    · exact natDegLe_zero _
    · by_cases hD : D = 0
      · subst hD
        have hlin0 : e.lin = 0 := by unfold Power.deg at he; omega
        have hlog0 : e.log = 0 := by unfold Power.deg at he; omega
        have hmul0 : Nat.mul 0 d = 0 := by simp
        rw [hmul0]; unfold natDegLe; simp only [↓reduceIte]
        rw [hlin0, hlog0]
        unfold Power.times
        change Power.mk (z.lin * 0 + 0) (z.log * 0 + 0) = Power.mk 0 0
        simp
      · have hDd0 : Nat.mul D d ≠ 0 := by simp only [Nat.mul_eq]; exact Nat.mul_ne_zero hD hd
        unfold natDegLe; rw [if_neg hDd0]
        have hadd : (z.times e.lin + ⟨0, e.log⟩).deg = z.deg * e.lin + e.log := by
          unfold Power.times Power.deg
          change (z.lin * e.lin + 0) + (z.log * e.lin + e.log) = (z.lin + z.log) * e.lin + e.log
          ring
        rw [hadd, Nat.mul_eq]
        have hzd : z.deg ≤ d := natDegLe_deg_le hz
        have hlin : z.deg * e.lin ≤ d * e.lin := Nat.mul_le_mul_right e.lin hzd
        have hlog : e.log ≤ d * e.log := Nat.le_mul_of_pos_left e.log (Nat.pos_of_ne_zero hd)
        have hsum : d * e.lin + d * e.log = d * e.deg := by unfold Power.deg; ring
        have hmul : d * e.deg ≤ d * D := Nat.mul_le_mul_left d he
        have hcomm : d * D = D * d := Nat.mul_comm d D
        omega

theorem natDegLe_clamp1 {z : Power} {d : ℕ} (hz : natDegLe z d) (hpos : z.deg ≠ 0) :
    natDegLe Power.digits (min d 1) := by
  by_cases hd : d = 0
  · subst hd
    have hz0 : z = 0 := by simpa [natDegLe] using hz
    subst hz0; exact absurd power_zero_deg_eq hpos
  · have hm : min d 1 = 1 := by omega
    rw [hm]; unfold natDegLe; simp only [Nat.one_ne_zero, ↓reduceIte]
    show Power.digits.deg ≤ 1; decide

theorem natDegLe_digits_clamp {p : Power} {d : ℕ} (hp : natDegLe p d) (h1 : p.deg ≤ 1) :
    natDegLe p (min d 1) := by
  by_cases hd : d = 0
  · subst hd; simpa using hp
  · have hm : min d 1 = 1 := by omega
    rw [hm]; unfold natDegLe; simp only [Nat.one_ne_zero, ↓reduceIte]; exact h1

/-! ## 2. Per-Variable `List ℕ` Operations & Tail-Closure -/

def listNatMax : List ℕ → ℕ
  | [] => 0
  | x :: r => fastMax x (listNatMax r)

def listNatSum : List ℕ → ℕ
  | [] => 0
  | x :: r => Nat.add x (listNatSum r)

def listNatLe : List ℕ → List ℕ → Prop
  | [], _ => True
  | x :: r, [] => x = 0 ∧ listNatLe r []
  | x :: r, y :: s => x ≤ y ∧ listNatLe r s

def listNatBle : List ℕ → List ℕ → Bool
  | [], _ => true
  | x :: r, [] => Nat.beq x 0 && listNatBle r []
  | x :: r, y :: s => Nat.ble x y && listNatBle r s

theorem listNatLe_of_ble : ∀ {a b : List ℕ}, listNatBle a b = true → listNatLe a b
  | [], _, _ => trivial
  | x :: r, [], h => by
    simp only [listNatBle, Bool.and_eq_true] at h
    exact ⟨Nat.eq_of_beq_eq_true h.1, listNatLe_of_ble h.2⟩
  | x :: r, y :: s, h => by
    simp only [listNatBle, Bool.and_eq_true] at h
    exact ⟨Nat.ble_eq.mp h.1, listNatLe_of_ble h.2⟩

theorem listNatLe_refl : ∀ l : List ℕ, listNatLe l l
  | [] => trivial
  | x :: r => ⟨le_refl x, listNatLe_refl r⟩

theorem listNatLe_trans : ∀ {a b c : List ℕ}, listNatLe a b → listNatLe b c → listNatLe a c
  | [], _, _, _, _ => trivial
  | _ :: _, [], [], h1, _ => h1
  | _ :: _, [], _ :: _, h1, _ => ⟨by have := h1.1; omega, listNatLe_trans h1.2 trivial⟩
  | _ :: _, _ :: _, [], h1, h2 => ⟨by have := h1.1; have := h2.1; omega, listNatLe_trans h1.2 h2.2⟩
  | _ :: _, _ :: _, _ :: _, h1, h2 => ⟨le_trans h1.1 h2.1, listNatLe_trans h1.2 h2.2⟩

theorem listNatLe_headD {a b : List ℕ} (h : listNatLe a b) : a.headD 0 ≤ b.headD 0 := by
  cases a with
  | nil => exact Nat.zero_le _
  | cons x r =>
    cases b with
    | nil => simp [h.1]
    | cons y s => exact h.1

theorem listNatLe_tail {a b : List ℕ} (h : listNatLe a b) : listNatLe a.tail b.tail := by
  cases a with
  | nil => trivial
  | cons _ _ =>
    cases b with
    | nil => exact h.2
    | cons _ _ => exact h.2

/-- Trim trailing `0`s to keep `List ℕ` compact. -/
def trimNat : List ℕ → List ℕ
  | [] => []
  | x :: r =>
    match trimNat r with
    | [] => if x == 0 then [] else [x]
    | t => x :: t

theorem listNatLe_trimNat : ∀ l : List ℕ, listNatLe l (trimNat l)
  | [] => trivial
  | x :: r => by
    have ih := listNatLe_trimNat r
    unfold trimNat
    cases htr : trimNat r with
    | nil =>
      rw [htr] at ih
      by_cases hx : x = 0
      · simp only [hx, beq_self_eq_true, ↓reduceIte]; exact ⟨rfl, ih⟩
      · simp only [beq_iff_eq, hx, ↓reduceIte]; exact ⟨le_refl x, ih⟩
    | cons a s =>
      rw [htr] at ih
      exact ⟨le_refl x, ih⟩

theorem listNatLe_trimNat_rev : ∀ l : List ℕ, listNatLe (trimNat l) l
  | [] => trivial
  | x :: r => by
    have ih := listNatLe_trimNat_rev r
    unfold trimNat
    cases htr : trimNat r with
    | nil =>
      rw [htr] at ih
      by_cases hx : x = 0
      · simp only [hx, beq_self_eq_true, ↓reduceIte]; trivial
      · simp only [beq_iff_eq, hx, ↓reduceIte]; exact ⟨le_refl x, trivial⟩
    | cons a s =>
      rw [htr] at ih
      exact ⟨le_refl x, ih⟩

/-- Pointwise `fastMax` of two `List ℕ`. -/
def listNatZipMax : List ℕ → List ℕ → List ℕ
  | [], b => b
  | a, [] => a
  | x :: r, y :: s => fastMax x y :: listNatZipMax r s

theorem listNatLe_zipMax_left : ∀ a b : List ℕ, listNatLe a (listNatZipMax a b)
  | [], _ => trivial
  | _ :: _, [] => listNatLe_refl _
  | x :: r, y :: s => ⟨le_fastMax_left x y, listNatLe_zipMax_left r s⟩

theorem listNatLe_zipMax_right : ∀ a b : List ℕ, listNatLe b (listNatZipMax a b)
  | [], _ => listNatLe_refl _
  | _ :: _, [] => trivial
  | x :: r, y :: s => ⟨le_fastMax_right x y, listNatLe_zipMax_right r s⟩

/-- Pointwise exact `Nat.add` of two `List ℕ` (for tail-free multiplication). -/
def listNatZipAdd : List ℕ → List ℕ → List ℕ
  | [], b => b
  | a, [] => a
  | x :: r, y :: s => Nat.add x y :: listNatZipAdd r s

theorem listNatZipAdd_headD (a b : List ℕ) :
    (listNatZipAdd a b).headD 0 = Nat.add (a.headD 0) (b.headD 0) := by
  cases a with
  | nil => cases b <;> simp [listNatZipAdd]
  | cons x r => cases b with
    | nil => simp [listNatZipAdd]
    | cons y s => rfl

theorem listNatZipAdd_tail (a b : List ℕ) :
    (listNatZipAdd a b).tail = listNatZipAdd a.tail b.tail := by
  cases a with
  | nil => cases b <;> rfl
  | cons x r => cases b with
    | nil => cases r <;> rfl
    | cons y s => rfl

theorem listNatLe_zipAdd_left : ∀ a b : List ℕ, listNatLe a (listNatZipAdd a b)
  | [], _ => trivial
  | _ :: _, [] => listNatLe_refl _
  | x :: r, y :: s => ⟨by simp only [Nat.add_eq]; omega, listNatLe_zipAdd_left r s⟩

theorem listNatLe_zipAdd_right : ∀ a b : List ℕ, listNatLe b (listNatZipAdd a b)
  | [], _ => listNatLe_refl _
  | _ :: _, [] => trivial
  | x :: r, y :: s => ⟨by simp only [Nat.add_eq]; omega, listNatLe_zipAdd_right r s⟩

/-- Tail-closure up to width `w`: every nonzero tail at index `j < w` is propagated to
all `degs[i]` and `tails[i]` for `j ≤ i < w`. -/
def VecNatTailClosed : ℕ → ℕ → List ℕ → List ℕ → Prop
  | 0, _, _, _ => True
  | w' + 1, pref, degs, tails =>
    let p' := fastMax pref (tails.headD 0)
    p' ≤ degs.headD 0 ∧ p' ≤ tails.headD 0 ∧
    VecNatTailClosed w' p' degs.tail tails.tail

theorem vecNatTailClosed_nil_tails : ∀ (w : ℕ) (degs : List ℕ), VecNatTailClosed w 0 degs []
  | 0, _ => trivial
  | w' + 1, degs => by
    unfold VecNatTailClosed
    have h0 : fastMax 0 (([] : List ℕ).headD 0) = 0 := by simp [fastMax_eq_max]
    rw [h0]
    exact ⟨Nat.zero_le _, Nat.zero_le _, vecNatTailClosed_nil_tails w' degs.tail⟩

/-- O(w) tail-closure pass. -/
def vnCloseGo : ℕ → ℕ → List ℕ → List ℕ → List ℕ × List ℕ
  | 0, _, _, _ => ([], [])
  | w' + 1, pref, degs, tails =>
    let p' := fastMax pref (tails.headD 0)
    let (dr, tr) := vnCloseGo w' p' degs.tail tails.tail
    (fastMax (degs.headD 0) p' :: dr, p' :: tr)

/-- Fast-path tail-closure: returns `(degs, [])` directly when `tails = []`! -/
def vnCloseTails (w : ℕ) (degs tails : List ℕ) : List ℕ × List ℕ :=
  match tails with
  | [] => (degs, [])
  | _ => vnCloseGo w 0 degs tails

theorem vnCloseGo_tailClosed : ∀ (w pref : ℕ) (degs tails : List ℕ),
    VecNatTailClosed w pref (vnCloseGo w pref degs tails).1 (vnCloseGo w pref degs tails).2
  | 0, _, _, _ => trivial
  | w' + 1, pref, degs, tails => by
    unfold vnCloseGo VecNatTailClosed
    dsimp only [List.headD_cons, List.tail_cons]
    have hmax : fastMax pref (fastMax pref (tails.headD 0)) = fastMax pref (tails.headD 0) := by
      simp only [fastMax_eq_max]; omega
    rw [hmax]
    exact ⟨le_fastMax_right _ _, le_refl _, vnCloseGo_tailClosed w' _ degs.tail tails.tail⟩

theorem vnCloseGo_le_degs : ∀ (w pref : ℕ) (degs tails : List ℕ),
    listNatLe (degs.take w) (vnCloseGo w pref degs tails).1
  | 0, _, _, _ => by simp [listNatLe]
  | w' + 1, pref, [], tails => by simp [listNatLe]
  | w' + 1, pref, d :: dr, tails => by
    simp only [List.take_succ_cons, vnCloseGo, listNatLe, List.headD_cons, List.tail_cons]
    exact ⟨le_fastMax_left _ _, vnCloseGo_le_degs w' _ dr tails.tail⟩

theorem vnCloseGo_le_tails : ∀ (w pref : ℕ) (degs tails : List ℕ),
    listNatLe (tails.take w) (vnCloseGo w pref degs tails).2
  | 0, _, _, _ => by simp [listNatLe]
  | w' + 1, pref, degs, [] => by simp [listNatLe]
  | w' + 1, pref, degs, t :: tr => by
    simp only [List.take_succ_cons, vnCloseGo, listNatLe, List.headD_cons, List.tail_cons]
    exact ⟨le_fastMax_right _ _, vnCloseGo_le_tails w' _ degs.tail tr⟩

theorem vnCloseTails_tailClosed (w : ℕ) (degs tails : List ℕ) :
    VecNatTailClosed w 0 (vnCloseTails w degs tails).1 (vnCloseTails w degs tails).2 := by
  unfold vnCloseTails
  cases tails with
  | nil => exact vecNatTailClosed_nil_tails w degs
  | cons _ _ => exact vnCloseGo_tailClosed w 0 degs _

/-! ## 3. `VecNatMonoShape` & `VecNatMonoLe` -/

/-- Structural per-coordinate exact-`Nat` bound on a `Monomial`:
- `[]` is always valid;
- `[p]` uses `tails.headD 0`;
- `p :: q :: r` uses `degs.headD 0` for `p` and recurses on `q :: r` with `.tail`. -/
def VecNatMonoShape : Monomial → List ℕ → List ℕ → Prop
  | [], _, _ => True
  | [p], _, tails => natDegLe p (tails.headD 0)
  | p :: q :: r, degs, tails =>
      natDegLe p (degs.headD 0) ∧ VecNatMonoShape (q :: r) degs.tail tails.tail

/-- Full per-variable monomial bound: length `≤ w` AND per-coordinate `VecNatMonoShape`. -/
def VecNatMonoLe (a : Monomial) (w : ℕ) (degs tails : List ℕ) : Prop :=
  a.length ≤ w ∧ VecNatMonoShape a degs tails

theorem VecNatMonoShape.mono : ∀ {a : Monomial} {d1 d2 t1 t2 : List ℕ},
    VecNatMonoShape a d1 t1 → listNatLe d1 d2 → listNatLe t1 t2 → VecNatMonoShape a d2 t2
  | [], _, _, _, _, _, _, _ => trivial
  | [_], _, _, _, _, h, _, ht => natDegLe_mono h (listNatLe_headD ht)
  | _ :: _ :: _, _, _, _, _, h, hd, ht =>
      ⟨natDegLe_mono h.1 (listNatLe_headD hd),
       VecNatMonoShape.mono h.2 (listNatLe_tail hd) (listNatLe_tail ht)⟩

theorem VecNatMonoShape.of_take : ∀ {a : Monomial} {w : ℕ} {degs tails : List ℕ},
    a.length ≤ w → VecNatMonoShape a degs tails → VecNatMonoShape a (degs.take w) (tails.take w)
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
      have h1 : natDegLe p ((degs.take (w' + 1)).headD 0) := by
        cases degs with | nil => exact h.1 | cons _ _ => exact h.1
      have h2 : VecNatMonoShape (q :: r) (degs.take (w' + 1)).tail (tails.take (w' + 1)).tail := by
        have hdt : (degs.take (w' + 1)).tail = degs.tail.take w' := by cases degs <;> simp
        have htt : (tails.take (w' + 1)).tail = tails.tail.take w' := by cases tails <;> simp
        rw [hdt, htt]
        exact VecNatMonoShape.of_take hlen' h.2
      exact ⟨h1, h2⟩

theorem VecNatMonoLe.mono {a : Monomial} {w1 w2 : ℕ} {d1 d2 t1 t2 : List ℕ}
    (h : VecNatMonoLe a w1 d1 t1) (hw : w1 ≤ w2) (hd : listNatLe d1 d2) (ht : listNatLe t1 t2) :
    VecNatMonoLe a w2 d2 t2 :=
  ⟨le_trans h.1 hw, h.2.mono hd ht⟩

theorem VecNatMonoLe.closeTails {a : Monomial} {w : ℕ} {degs tails : List ℕ}
    (h : VecNatMonoLe a w degs tails) :
    VecNatMonoLe a w (vnCloseTails w degs tails).1 (vnCloseTails w degs tails).2 := by
  refine ⟨h.1, ?_⟩
  unfold vnCloseTails
  cases tails with
  | nil => exact h.2
  | cons t tr =>
    exact (VecNatMonoShape.of_take h.1 h.2).mono (vnCloseGo_le_degs w 0 degs (t :: tr))
      (vnCloseGo_le_tails w 0 degs (t :: tr))

theorem vecNatMonoShape_headD_le : ∀ {a : Monomial} {degs tails : List ℕ},
    VecNatMonoShape a degs tails →
    (a.headD 0).deg ≤ fastMax (degs.headD 0) (tails.headD 0)
  | [], _, _, _ => by simp
  | [p], _, tails, h => le_trans (natDegLe_deg_le h) (le_fastMax_right _ _)
  | p :: _ :: _, degs, _, h => le_trans (natDegLe_deg_le h.1) (le_fastMax_left _ _)

theorem vecNatMonoShape_all_le : ∀ {a : Monomial} {degs tails : List ℕ},
    VecNatMonoShape a degs tails →
    ∀ e ∈ a, e.deg ≤ fastMax (listNatMax degs) (listNatMax tails)
  | [], _, _, _, _, he => by cases he
  | [p], degs, tails, h, e, he => by
    simp only [List.mem_singleton] at he; subst he
    have hlt : tails.headD 0 ≤ listNatMax tails := by
      cases tails with | nil => exact le_refl 0 | cons t tr => exact le_fastMax_left t _
    exact le_trans (le_trans (natDegLe_deg_le h) hlt) (le_fastMax_right _ _)
  | p :: q :: r, degs, tails, h, e, he => by
    rcases List.mem_cons.mp he with rfl | her
    · have hld : degs.headD 0 ≤ listNatMax degs := by
        cases degs with | nil => exact le_refl 0 | cons d dr => exact le_fastMax_left d _
      exact le_trans (le_trans (natDegLe_deg_le h.1) hld) (le_fastMax_left _ _)
    · have ih := vecNatMonoShape_all_le h.2 e her
      have hdt : listNatMax degs.tail ≤ listNatMax degs := by
        cases degs with | nil => exact le_refl 0 | cons d dr => exact le_fastMax_right d _
      have htt : listNatMax tails.tail ≤ listNatMax tails := by
        cases tails with | nil => exact le_refl 0 | cons t tr => exact le_fastMax_right t _
      simp only [fastMax_eq_max] at ih ⊢; omega

theorem vecNatMonoShape_sum_deg_le : ∀ {a : Monomial} {degs tails : List ℕ},
    VecNatMonoShape a degs tails →
    a.sum.deg ≤ Nat.add (listNatSum degs) (listNatMax tails)
  | [], _, _, _ => by
    have h0 : ([] : Monomial).sum.deg = 0 := rfl
    rw [h0]; exact Nat.zero_le _
  | [p], degs, tails, h => by
    have hsum : ([p] : Monomial).sum.deg = p.deg := by
      simp [List.sum_singleton]
    have hlt : tails.headD 0 ≤ listNatMax tails := by
      cases tails with | nil => exact le_refl 0 | cons t tr => exact le_fastMax_left t _
    have hp := natDegLe_deg_le h
    rw [hsum, Nat.add_eq]; omega
  | p :: q :: r, degs, tails, h => by
    have hsum : (p :: q :: r : Monomial).sum.deg = p.deg + (q :: r : Monomial).sum.deg := by
      simp only [List.sum_cons]; exact power_deg_add p _
    have hp := natDegLe_deg_le h.1
    have ih := vecNatMonoShape_sum_deg_le h.2
    have hds : degs.headD 0 + listNatSum degs.tail = listNatSum degs := by
      cases degs with | nil => simp [listNatSum] | cons d dr => simp [listNatSum, Nat.add_eq]
    have htt : listNatMax tails.tail ≤ listNatMax tails := by
      cases tails with | nil => exact le_refl 0 | cons t tr => exact le_fastMax_right t _
    rw [hsum]; simp only [Nat.add_eq] at ih ⊢; omega

theorem VecNatMonoLe.toMonoLe {a : Monomial} {w : ℕ} {degs tails : List ℕ}
    (h : VecNatMonoLe a w degs tails) :
    MonoLe a w (fastMax (listNatMax degs) (listNatMax tails)) :=
  ⟨h.1, vecNatMonoShape_all_le h.2⟩

theorem vecNatMonoShape_of_monoLe : ∀ {a : Monomial} {w d : ℕ},
    MonoLe a w d → 0 < d →
    VecNatMonoShape a (List.replicate w d) (List.replicate w d)
  | [], _, _, _, _ => trivial
  | [p], w, d, h, hd => by
    cases w with
    | zero => have := h.1; simp at this
    | succ w' =>
      unfold VecNatMonoShape natDegLe
      simp only [List.replicate_succ, List.headD_cons, Nat.ne_of_gt hd, ↓reduceIte]
      exact h.2 p (List.mem_cons_self ..)
  | p :: q :: r, w, d, h, hd => by
    cases w with
    | zero => have := h.1; simp at this
    | succ w' =>
      refine ⟨?_, ?_⟩
      · unfold natDegLe
        simp only [List.replicate_succ, List.headD_cons, Nat.ne_of_gt hd, ↓reduceIte]
        exact h.2 p (List.mem_cons_self ..)
      · simp only [List.replicate_succ, List.tail_cons]
        exact vecNatMonoShape_of_monoLe
          ⟨by have := h.1; simp at this ⊢; omega, fun e he => h.2 e (List.mem_cons_of_mem p he)⟩ hd

/-! ### `Monomial.join max` Under `VecNatTailClosed` -/

private theorem vecNatMonoShape_map_max :
    ∀ {b : Monomial} {w : ℕ} {s : Power} {pref : ℕ} {degs tails : List ℕ},
      b.length ≤ w → VecNatMonoShape b degs tails → natDegLe s pref → VecNatTailClosed w pref degs tails →
      VecNatMonoShape (b.map (Max.max s)) degs tails
  | [], _, _, _, _, _, _, _, _, _ => trivial
  | [c], w, s, pref, degs, tails, hlen, hb, hs, htc => by
    cases w with
    | zero => simp at hlen
    | succ w' =>
      simp only [List.map_cons, List.map_nil, VecNatMonoShape]
      exact natDegLe_mono (natDegLe_max hs hb) htc.2.1
  | c :: d :: r, w, s, pref, degs, tails, hlen, hb, hs, htc => by
    cases w with
    | zero => simp at hlen
    | succ w' =>
      simp only [List.map_cons, VecNatMonoShape]
      have hlen' : (d :: r).length ≤ w' := by simp at hlen ⊢; omega
      have hhead : natDegLe (Max.max s c) (degs.headD 0) := by
        have hs' : natDegLe s (degs.headD 0) :=
          natDegLe_mono hs (le_trans (le_fastMax_left _ _) htc.1)
        have hm := natDegLe_max hs' hb.1
        have hid : fastMax (degs.headD 0) (degs.headD 0) = degs.headD 0 := by
          simp [fastMax_eq_max]
        rwa [hid] at hm
      have hsNext : natDegLe s (fastMax pref (tails.headD 0)) :=
        natDegLe_mono hs (le_fastMax_left _ _)
      exact ⟨hhead, vecNatMonoShape_map_max hlen' hb.2 hsNext htc.2.2⟩

theorem vecNatMonoLe_join_max :
    ∀ {a b : Monomial} {w pref : ℕ} {degs tails : List ℕ},
      VecNatMonoLe a w degs tails → VecNatMonoLe b w degs tails → VecNatTailClosed w pref degs tails →
      VecNatMonoLe (join Max.max a b) w degs tails
  | [], b, _, _, _, _, _, hb, _ => hb
  | a :: ar, [], _, _, _, _, ha, _, _ => ha
  | [s], c :: cr, w, pref, degs, tails, ha, hb, htc => by
    cases w with
    | zero => have := hb.1; simp at this
    | succ w' =>
      have hs : natDegLe s (fastMax pref (tails.headD 0)) :=
        natDegLe_mono ha.2 (le_fastMax_right _ _)
      have htc' : VecNatTailClosed (w' + 1) (fastMax pref (tails.headD 0)) degs tails := by
        unfold VecNatTailClosed at htc ⊢
        have hidem : fastMax (fastMax pref (tails.headD 0)) (tails.headD 0) =
            fastMax pref (tails.headD 0) := by simp only [fastMax_eq_max]; omega
        rw [hidem]; exact htc
      exact ⟨by simp only [join, List.length_map]; exact hb.1, vecNatMonoShape_map_max hb.1 hb.2 hs htc'⟩
  | a :: b :: r, [t], w, pref, degs, tails, ha, hb, htc => by
    cases w with
    | zero => have := ha.1; simp at this
    | succ w' =>
      have ht : natDegLe t (fastMax pref (tails.headD 0)) :=
        natDegLe_mono hb.2 (le_fastMax_right _ _)
      have htc' : VecNatTailClosed (w' + 1) (fastMax pref (tails.headD 0)) degs tails := by
        unfold VecNatTailClosed at htc ⊢
        have hidem : fastMax (fastMax pref (tails.headD 0)) (tails.headD 0) =
            fastMax pref (tails.headD 0) := by simp only [fastMax_eq_max]; omega
        rw [hidem]; exact htc
      have hcomm : (a :: b :: r).map (Max.max · t) = (a :: b :: r).map (Max.max t) := by
        refine List.map_congr_left fun x _ => ?_
        cases x; cases t
        change Power.mk (Max.max _ _) (Max.max _ _ - Max.max _ _) = Power.mk (Max.max _ _) (Max.max _ _ - Max.max _ _)
        congr 1 <;> omega
      show VecNatMonoLe ((a :: b :: r).map (Max.max · t)) _ _ _
      rw [hcomm]
      exact ⟨by simp only [List.length_map]; exact ha.1, vecNatMonoShape_map_max ha.1 ha.2 ht htc'⟩
  | a :: b :: r, c :: d :: u, w, pref, degs, tails, ha, hb, htc => by
    cases w with
    | zero => have := ha.1; simp at this
    | succ w' =>
      have hlenA : (b :: r).length ≤ w' := by have := ha.1; simp at this ⊢; omega
      have hlenB : (d :: u).length ≤ w' := by have := hb.1; simp at this ⊢; omega
      have ih := vecNatMonoLe_join_max (w := w') (pref := fastMax pref (tails.headD 0))
        ⟨hlenA, ha.2.2⟩ ⟨hlenB, hb.2.2⟩ htc.2.2
      have hne : join Max.max (b :: r) (d :: u) ≠ [] := join_ne_nil (by simp)
      rcases List.exists_cons_of_ne_nil hne with ⟨h, tl, hEq⟩
      show VecNatMonoLe (Max.max a c :: join Max.max (b :: r) (d :: u)) (w' + 1) degs tails
      rw [hEq] at ih ⊢
      refine ⟨by have h1 := ih.1; simp only [List.length_cons] at h1 ⊢; omega, ?_, ih.2⟩
      have hm := natDegLe_max ha.2.1 hb.2.1
      have hid : fastMax (degs.headD 0) (degs.headD 0) = degs.headD 0 := by simp [fastMax_eq_max]
      rwa [hid] at hm

private theorem vecNat_put_le {a : Monomial} {B : List Monomial} {w : ℕ} {degs tails : List ℕ}
    (ha : VecNatMonoLe a w degs tails) (hB : ∀ b ∈ B, VecNatMonoLe b w degs tails) :
    ∀ b ∈ put a B, VecNatMonoLe b w degs tails := by
  intro b hb
  unfold put at hb
  split at hb
  · exact hB b hb
  · rcases List.mem_cons.mp hb with rfl | hf
    · exact ha
    · exact hB b (List.mem_filter.mp hf).1

theorem vecNat_maximal_le {A : List Monomial} {w : ℕ} {degs tails : List ℕ}
    (hA : ∀ a ∈ A, VecNatMonoLe a w degs tails) :
    ∀ a ∈ maximal A, VecNatMonoLe a w degs tails := by
  induction A with
  | nil => intro _ h; cases h
  | cons a r ih =>
    exact vecNat_put_le (hA a (List.mem_cons_self ..)) (ih fun b hb => hA b (List.mem_cons_of_mem a hb))

private theorem vecNat_absorb_le {a : Monomial} {B : List Monomial} {w : ℕ} {degs tails : List ℕ}
    (ha : VecNatMonoLe a w degs tails) (hB : ∀ b ∈ B, VecNatMonoLe b w degs tails)
    (htc : VecNatTailClosed w 0 degs tails) :
    ∀ b ∈ absorb a B, VecNatMonoLe b w degs tails := by
  unfold absorb
  split
  · exact vecNat_put_le ha hB
  · rename_i hnot
    have hne' : B ≠ [] := by
      intro h; subst h
      have : (decide (([] : List Monomial).length < Monomial.room) || ([] : List Monomial).any a.ble) = true := by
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
    have hjoin : VecNatMonoLe (join Max.max a (closest a B)) w degs tails :=
      vecNatMonoLe_join_max ha (hB _ hcm) htc
    exact vecNat_put_le hjoin hB

theorem vecNat_prune_le {A : List Monomial} {w : ℕ} {degs tails : List ℕ}
    (hA : ∀ a ∈ A, VecNatMonoLe a w degs tails) (htc : VecNatTailClosed w 0 degs tails) :
    ∀ a ∈ prune A, VecNatMonoLe a w degs tails := by
  have hsorted : ∀ a ∈ sorted A, VecNatMonoLe a w degs tails := by
    intro a ha
    unfold sorted at ha
    rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
    have hp' := (List.mergeSort_perm _ _).subset hp
    rcases List.mem_map.mp hp' with ⟨x, hx, hEq⟩
    cases hEq
    exact hA x hx
  have hfold : ∀ l : List Monomial, (∀ a ∈ l, VecNatMonoLe a w degs tails) →
      ∀ a ∈ l.foldr absorb [], VecNatMonoLe a w degs tails := by
    intro l hl
    induction l with
    | nil => intro _ h; cases h
    | cons x r ih =>
      exact vecNat_absorb_le (hl x (List.mem_cons_self ..)) (ih fun y hy => hl y (List.mem_cons_of_mem x hy)) htc
  exact hfold (sorted A) hsorted

theorem vecNat_union_le {A B : List Monomial} {w : ℕ} {degs tails : List ℕ}
    (hA : ∀ a ∈ A, VecNatMonoLe a w degs tails) (hB : ∀ b ∈ B, VecNatMonoLe b w degs tails)
    (htc : VecNatTailClosed w 0 degs tails) :
    ∀ c ∈ union A B, VecNatMonoLe c w degs tails := by
  have hfoldPut : ∀ (xs ys : List Monomial),
      (∀ x ∈ xs, VecNatMonoLe x w degs tails) → (∀ y ∈ ys, VecNatMonoLe y w degs tails) →
      ∀ z ∈ xs.foldr put ys, VecNatMonoLe z w degs tails := by
    intro xs; induction xs with
    | nil => intro _ _ hy; exact hy
    | cons x r ih =>
      intro ys hx hy
      exact vecNat_put_le (hx x (List.mem_cons_self ..)) (ih ys (fun u hu => hx u (List.mem_cons_of_mem x hu)) hy)
  unfold union
  generalize hC : (if A.length ≤ B.length then A.foldr put B else B.foldr put A) = C
  have hC_le : ∀ z ∈ C, VecNatMonoLe z w degs tails := by
    rw [← hC]; split
    · exact hfoldPut A B hA hB
    · exact hfoldPut B A hB hA
  dsimp only
  split
  · exact hC_le
  · have hsorted : ∀ z ∈ sorted C, VecNatMonoLe z w degs tails := by
      intro z hz
      unfold sorted at hz
      rcases List.mem_map.mp hz with ⟨p, hp, rfl⟩
      have hp' := (List.mergeSort_perm _ _).subset hp
      rcases List.mem_map.mp hp' with ⟨x, hx, hEq⟩
      cases hEq
      exact hC_le x hx
    have hlow : ∀ z ∈ ((sorted C).splitAt (C.length - Monomial.room)).1, VecNatMonoLe z w degs tails := by
      intro z hz; simp only [List.splitAt_eq] at hz; exact hsorted z (List.mem_of_mem_take hz)
    have hhigh : ∀ z ∈ ((sorted C).splitAt (C.length - Monomial.room)).2, VecNatMonoLe z w degs tails := by
      intro z hz; simp only [List.splitAt_eq] at hz; exact hsorted z (List.mem_of_mem_drop hz)
    have hfold : ∀ (xs ys : List Monomial),
        (∀ x ∈ xs, VecNatMonoLe x w degs tails) → (∀ y ∈ ys, VecNatMonoLe y w degs tails) →
        ∀ z ∈ xs.foldr absorb ys, VecNatMonoLe z w degs tails := by
      intro xs; induction xs with
      | nil => intro _ _ hy; exact hy
      | cons x r ih =>
        intro ys hx hy
        exact vecNat_absorb_le (hx x (List.mem_cons_self ..)) (ih ys (fun u hu => hx u (List.mem_cons_of_mem x hu)) hy) htc
    exact hfold _ _ hlow hhigh

/-! ### `Monomial.join (· + ·)` in Linear Time `O(w)` -/

def vnMulVecsGo : ℕ → ℕ → ℕ →
    List ℕ → List ℕ → List ℕ → List ℕ →
    List ℕ × List ℕ
  | 0, _, _, _, _, _, _ => ([], [])
  | w' + 1, pPref, qPref, pd, pt, qd, qt =>
    let pp := fastMax pPref (pt.headD 0)
    let qp := fastMax qPref (qt.headD 0)
    let d := Nat.add (fastMax (pd.headD 0) pp) (fastMax (qd.headD 0) qp)
    let t := Nat.add pp qp
    let (dr, tr) := vnMulVecsGo w' pp qp pd.tail pt.tail qd.tail qt.tail
    (d :: dr, t :: tr)

/-- O(w) monomial-product vector merge with O(1) fast path when both `tails = []`! -/
def vnMulVecs (w : ℕ) (pd pt qd qt : List ℕ) : List ℕ × List ℕ :=
  match pt, qt with
  | [], [] => (listNatZipAdd pd qd, [])
  | _, _ => vnMulVecsGo w 0 0 pd pt qd qt

private theorem vnMulVecsGo_tailClosed :
    ∀ (w pPref qPref : ℕ) (pd pt qd qt : List ℕ),
      VecNatTailClosed w (Nat.add pPref qPref)
        (vnMulVecsGo w pPref qPref pd pt qd qt).1 (vnMulVecsGo w pPref qPref pd pt qd qt).2
  | 0, _, _, _, _, _, _ => trivial
  | w' + 1, pPref, qPref, pd, pt, qd, qt => by
    unfold vnMulVecsGo VecNatTailClosed
    dsimp only [List.headD_cons, List.tail_cons]
    have hmax : fastMax (Nat.add pPref qPref)
        (Nat.add (fastMax pPref (pt.headD 0)) (fastMax qPref (qt.headD 0))) =
        Nat.add (fastMax pPref (pt.headD 0)) (fastMax qPref (qt.headD 0)) := by
      simp only [fastMax_eq_max, Nat.add_eq]; omega
    rw [hmax]
    refine ⟨by simp only [fastMax_eq_max, Nat.add_eq]; omega, le_refl _, ?_⟩
    exact vnMulVecsGo_tailClosed w' _ _ pd.tail pt.tail qd.tail qt.tail

theorem vnMulVecs_tailClosed (w : ℕ) (pd pt qd qt : List ℕ) :
    VecNatTailClosed w 0 (vnMulVecs w pd pt qd qt).1 (vnMulVecs w pd pt qd qt).2 := by
  unfold vnMulVecs
  cases pt with
  | nil =>
    cases qt with
    | nil => exact vecNatTailClosed_nil_tails w _
    | cons _ _ => exact vnMulVecsGo_tailClosed w 0 0 pd [] qd _
  | cons _ _ => exact vnMulVecsGo_tailClosed w 0 0 pd _ qd qt

private theorem vecNatMonoShape_join_add_notail :
    ∀ {a b : Monomial} {pd qd : List ℕ},
      VecNatMonoShape a pd [] → VecNatMonoShape b qd [] →
      VecNatMonoShape (join (· + ·) a b) (listNatZipAdd pd qd) []
  | [], b, pd, qd, _, hb => hb.mono (listNatLe_zipAdd_right pd qd) trivial
  | a :: ar, [], pd, qd, ha, _ => ha.mono (listNatLe_zipAdd_left pd qd) trivial
  | [s], c :: cr, pd, qd, ha, hb => by
    have hs0 : s = 0 := by simpa [VecNatMonoShape, natDegLe] using ha
    subst hs0
    have hmap : (c :: cr).map ((0 : Power) + ·) = c :: cr := List.map_id'' power_add_zero_left _
    show VecNatMonoShape ((c :: cr).map ((0 : Power) + ·)) _ []
    rw [hmap]
    exact hb.mono (listNatLe_zipAdd_right pd qd) trivial
  | a :: b :: r, [t], pd, qd, ha, hb => by
    have ht0 : t = 0 := by simpa [VecNatMonoShape, natDegLe] using hb
    subst ht0
    have hmap : (a :: b :: r).map (· + (0 : Power)) = a :: b :: r := List.map_id'' power_add_zero_right _
    show VecNatMonoShape ((a :: b :: r).map (· + (0 : Power))) _ []
    rw [hmap]
    exact ha.mono (listNatLe_zipAdd_left pd qd) trivial
  | a :: b :: r, c :: d :: u, pd, qd, ha, hb => by
    have ih := vecNatMonoShape_join_add_notail ha.2 hb.2
    have hne : join (· + ·) (b :: r) (d :: u) ≠ [] := join_ne_nil (by simp)
    rcases List.exists_cons_of_ne_nil hne with ⟨h, tl, hEq⟩
    show VecNatMonoShape ((a + c) :: join (· + ·) (b :: r) (d :: u)) (listNatZipAdd pd qd) []
    rw [hEq] at ih ⊢
    refine ⟨?_, ?_⟩
    · rw [listNatZipAdd_headD]; exact natDegLe_add ha.1 hb.1
    · rw [listNatZipAdd_tail]; exact ih

private theorem vecNatMonoShape_map_add_left :
    ∀ {b : Monomial} {w : ℕ} {s : Power} {pPref qPref : ℕ}
      {pd pt qd qt : List ℕ},
      b.length ≤ w → VecNatMonoShape b qd qt → natDegLe s pPref →
      VecNatMonoShape (b.map (s + ·)) (vnMulVecsGo w pPref qPref pd pt qd qt).1 (vnMulVecsGo w pPref qPref pd pt qd qt).2
  | [], _, _, _, _, _, _, _, _, _, _, _ => trivial
  | [c], w, s, pPref, qPref, pd, pt, qd, qt, hlen, hb, hs => by
    cases w with
    | zero => simp at hlen
    | succ w' =>
      simp only [List.map_cons, List.map_nil, vnMulVecsGo, VecNatMonoShape, List.headD_cons]
      exact natDegLe_add (natDegLe_mono hs (le_fastMax_left _ _))
        (natDegLe_mono hb (le_fastMax_right _ _))
  | c :: d :: r, w, s, pPref, qPref, pd, pt, qd, qt, hlen, hb, hs => by
    cases w with
    | zero => simp at hlen
    | succ w' =>
      simp only [List.map_cons, vnMulVecsGo, VecNatMonoShape, List.headD_cons, List.tail_cons]
      have hlen' : (d :: r).length ≤ w' := by simp at hlen ⊢; omega
      refine ⟨natDegLe_add
        (natDegLe_mono hs (le_trans (le_fastMax_left _ _) (le_fastMax_right _ _)))
        (natDegLe_mono hb.1 (le_fastMax_left _ _)),
        vecNatMonoShape_map_add_left hlen' hb.2 (natDegLe_mono hs (le_fastMax_left _ _))⟩

private theorem vecNatMonoShape_map_add_right :
    ∀ {a : Monomial} {w : ℕ} {t : Power} {pPref qPref : ℕ}
      {pd pt qd qt : List ℕ},
      a.length ≤ w → VecNatMonoShape a pd pt → natDegLe t qPref →
      VecNatMonoShape (a.map (· + t)) (vnMulVecsGo w pPref qPref pd pt qd qt).1 (vnMulVecsGo w pPref qPref pd pt qd qt).2
  | [], _, _, _, _, _, _, _, _, _, _, _ => trivial
  | [s], w, t, pPref, qPref, pd, pt, qd, qt, hlen, ha, ht => by
    cases w with
    | zero => simp at hlen
    | succ w' =>
      simp only [List.map_cons, List.map_nil, vnMulVecsGo, VecNatMonoShape, List.headD_cons]
      exact natDegLe_add (natDegLe_mono ha (le_fastMax_right _ _))
        (natDegLe_mono ht (le_fastMax_left _ _))
  | a :: b :: r, w, t, pPref, qPref, pd, pt, qd, qt, hlen, ha, ht => by
    cases w with
    | zero => simp at hlen
    | succ w' =>
      simp only [List.map_cons, vnMulVecsGo, VecNatMonoShape, List.headD_cons, List.tail_cons]
      have hlen' : (b :: r).length ≤ w' := by simp at hlen ⊢; omega
      refine ⟨natDegLe_add
        (natDegLe_mono ha.1 (le_fastMax_left _ _))
        (natDegLe_mono ht (le_trans (le_fastMax_left _ _) (le_fastMax_right _ _))),
        vecNatMonoShape_map_add_right hlen' ha.2 (natDegLe_mono ht (le_fastMax_left _ _))⟩

private theorem vecNatMonoShape_join_add_go :
    ∀ {a b : Monomial} {w pPref qPref : ℕ} {pd pt qd qt : List ℕ},
      a.length ≤ w → b.length ≤ w → VecNatMonoShape a pd pt → VecNatMonoShape b qd qt →
      VecNatMonoShape (join (· + ·) a b) (vnMulVecsGo w pPref qPref pd pt qd qt).1 (vnMulVecsGo w pPref qPref pd pt qd qt).2
  | [], b, w, pPref, qPref, pd, pt, qd, qt, _, hlenB, _, hb => by
    have hmap : b.map ((0 : Power) + ·) = b := List.map_id'' power_add_zero_left b
    rw [show join (· + ·) [] b = b from rfl, ← hmap]
    exact vecNatMonoShape_map_add_left hlenB hb (natDegLe_zero _)
  | a :: ar, [], w, pPref, qPref, pd, pt, qd, qt, hlenA, _, ha, _ => by
    have hmap : (a :: ar).map (· + (0 : Power)) = a :: ar := List.map_id'' power_add_zero_right _
    rw [show join (· + ·) (a :: ar) [] = a :: ar from rfl, ← hmap]
    exact vecNatMonoShape_map_add_right hlenA ha (natDegLe_zero _)
  | [s], c :: cr, w, pPref, qPref, pd, pt, qd, qt, _, hlenB, ha, hb => by
    cases w with
    | zero => simp at hlenB
    | succ w' =>
      have hs : natDegLe s (fastMax pPref (pt.headD 0)) := natDegLe_mono ha (le_fastMax_right _ _)
      show VecNatMonoShape ((c :: cr).map (s + ·)) _ _
      cases cr with
      | nil =>
        simp only [List.map_cons, List.map_nil, vnMulVecsGo, VecNatMonoShape, List.headD_cons]
        exact natDegLe_add hs (natDegLe_mono hb (le_fastMax_right _ _))
      | cons d dr =>
        simp only [List.map_cons, vnMulVecsGo, VecNatMonoShape, List.headD_cons, List.tail_cons]
        have hlen' : (d :: dr).length ≤ w' := by simp at hlenB ⊢; omega
        exact ⟨natDegLe_add (natDegLe_mono hs (le_fastMax_right _ _)) (natDegLe_mono hb.1 (le_fastMax_left _ _)),
          vecNatMonoShape_map_add_left hlen' hb.2 hs⟩
  | a :: b :: r, [t], w, pPref, qPref, pd, pt, qd, qt, hlenA, _, ha, hb => by
    cases w with
    | zero => simp at hlenA
    | succ w' =>
      have ht : natDegLe t (fastMax qPref (qt.headD 0)) := natDegLe_mono hb (le_fastMax_right _ _)
      show VecNatMonoShape ((a :: b :: r).map (· + t)) _ _
      simp only [List.map_cons, vnMulVecsGo, VecNatMonoShape, List.headD_cons, List.tail_cons]
      have hlen' : (b :: r).length ≤ w' := by simp at hlenA ⊢; omega
      exact ⟨natDegLe_add (natDegLe_mono ha.1 (le_fastMax_left _ _)) (natDegLe_mono ht (le_fastMax_right _ _)),
        vecNatMonoShape_map_add_right hlen' ha.2 ht⟩
  | a :: b :: r, c :: d :: u, w, pPref, qPref, pd, pt, qd, qt, hlenA, hlenB, ha, hb => by
    cases w with
    | zero => simp at hlenA
    | succ w' =>
      have hlenA' : (b :: r).length ≤ w' := by simp at hlenA ⊢; omega
      have hlenB' : (d :: u).length ≤ w' := by simp at hlenB ⊢; omega
      have ih := vecNatMonoShape_join_add_go hlenA' hlenB' ha.2 hb.2
        (pPref := fastMax pPref (pt.headD 0)) (qPref := fastMax qPref (qt.headD 0))
      have hne : join (· + ·) (b :: r) (d :: u) ≠ [] := join_ne_nil (by simp)
      rcases List.exists_cons_of_ne_nil hne with ⟨h, tl, hEq⟩
      show VecNatMonoShape ((a + c) :: join (· + ·) (b :: r) (d :: u)) _ _
      rw [hEq] at ih ⊢
      simp only [vnMulVecsGo, VecNatMonoShape, List.headD_cons, List.tail_cons]
      exact ⟨natDegLe_add (natDegLe_mono ha.1 (le_fastMax_left _ _)) (natDegLe_mono hb.1 (le_fastMax_left _ _)), ih⟩

theorem vecNatMonoLe_join_add {a b : Monomial} {w1 w2 : ℕ} {pd pt qd qt : List ℕ}
    (ha : VecNatMonoLe a w1 pd pt) (hb : VecNatMonoLe b w2 qd qt) :
    let w := fastMax w1 w2
    let (d, t) := vnMulVecs w pd pt qd qt
    VecNatMonoLe (join (· + ·) a b) w d t := by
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
    | nil => exact vecNatMonoShape_join_add_notail ha.2 hb.2
    | cons _ _ =>
      exact vecNatMonoShape_join_add_go (le_trans ha.1 (le_fastMax_left _ _))
        (le_trans hb.1 (le_fastMax_right _ _)) ha.2 hb.2
  | cons _ _ =>
    exact vecNatMonoShape_join_add_go (le_trans ha.1 (le_fastMax_left _ _))
      (le_trans hb.1 (le_fastMax_right _ _)) ha.2 hb.2

theorem vecNat_products_le {A B : List Monomial} {w1 w2 : ℕ} {pd pt qd qt : List ℕ}
    (hA : ∀ a ∈ A, VecNatMonoLe a w1 pd pt) (hB : ∀ b ∈ B, VecNatMonoLe b w2 qd qt) :
    let w := fastMax w1 w2
    let (d, t) := vnMulVecs w pd pt qd qt
    ∀ c ∈ products A B, VecNatMonoLe c w d t := by
  dsimp only
  intro c hc
  have hAB : ∀ a ∈ A, VecNatMonoLe a (fastMax w1 w2)
      (vnMulVecs (fastMax w1 w2) pd pt qd qt).1 (vnMulVecs (fastMax w1 w2) pd pt qd qt).2 := by
    intro a ha
    have h0 : VecNatMonoLe [] w2 qd qt := ⟨Nat.zero_le _, trivial⟩
    have hj := vecNatMonoLe_join_add (hA a ha) h0
    have heq : join (· + ·) a [] = a := by cases a <;> rfl
    rw [heq] at hj; exact hj
  have hBA : ∀ b ∈ B, VecNatMonoLe b (fastMax w1 w2)
      (vnMulVecs (fastMax w1 w2) pd pt qd qt).1 (vnMulVecs (fastMax w1 w2) pd pt qd qt).2 := by
    intro b hb
    have h0 : VecNatMonoLe [] w1 pd pt := ⟨Nat.zero_le _, trivial⟩
    exact vecNatMonoLe_join_add h0 (hB b hb)
  unfold products at hc
  split at hc
  · exact hBA c hc
  · split at hc
    · exact hAB c hc
    · refine vecNat_prune_le ?_ (vnMulVecs_tailClosed _ _ _ _ _) c hc
      intro x hx
      rcases List.mem_flatMap.mp hx with ⟨a, ha, hx'⟩
      rcases List.mem_map.mp hx' with ⟨b, hb, rfl⟩
      exact vecNatMonoLe_join_add (hA a ha) (hB b hb)

/-! ## 4. `VecNatSummary`, `VecNatListLe`, `VecNatPolLe` & Bridges -/

structure VecNatSummary where
  bits  : ℕ
  width : ℕ
  degs  : List ℕ
  tails : List ℕ
  count : ℕ
  tiers : ℕ
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- Maximum single-coordinate degree across `degs` and `tails`. -/
def VecNatSummary.maxCoordDeg (s : VecNatSummary) : ℕ :=
  fastMax (listNatMax s.degs) (listNatMax s.tails)

/-- Exact total-degree bound on `Monomial.sum.deg` and `Pol.flat.deg`
(after tail-closure so it is preserved across `Pol.flat` unions; equals `listNatSum s.degs` when `tails = []`). -/
def VecNatSummary.maxDeg (s : VecNatSummary) : ℕ :=
  let dt := vnCloseTails s.width s.degs s.tails
  Nat.add (listNatSum dt.1) (listNatMax dt.2)

/-- Exact bound on `(a.headD 0).deg` and `P.top (fun a => (a.headD 0).deg)`. -/
def VecNatSummary.headDeg (s : VecNatSummary) : ℕ :=
  fastMax (s.degs.headD 0) (s.tails.headD 0)

def VecNatSummary.toPolSummary (s : VecNatSummary) : PolSummary :=
  ⟨s.bits, s.width, s.maxCoordDeg, s.count, s.tiers⟩

def VecNatSummary.ofLogSummary (ls : LogSummary) : VecNatSummary :=
  if ls.width == 0 then ⟨2 ^ ls.eb, 0, [], [], ls.count, ls.tiers⟩
  else ⟨2 ^ ls.eb, ls.width, List.replicate ls.width (2 ^ ls.ed), List.replicate ls.width (2 ^ ls.ed), ls.count, ls.tiers⟩

def VecNatSummary.Le (a b : VecNatSummary) : Prop :=
  a.bits ≤ b.bits ∧ a.width ≤ b.width ∧ listNatLe a.degs b.degs ∧ listNatLe a.tails b.tails ∧
  a.count ≤ b.count ∧ a.tiers ≤ b.tiers

def VecNatSummary.ble (a b : VecNatSummary) : Bool :=
  Nat.ble a.bits b.bits && Nat.ble a.width b.width &&
  listNatBle a.degs b.degs && listNatBle a.tails b.tails &&
  Nat.ble a.count b.count && Nat.ble a.tiers b.tiers

theorem VecNatSummary.Le.refl (a : VecNatSummary) : a.Le a :=
  ⟨le_refl _, le_refl _, listNatLe_refl _, listNatLe_refl _, le_refl _, le_refl _⟩

theorem VecNatSummary.Le.trans {a b c : VecNatSummary} (h1 : a.Le b) (h2 : b.Le c) : a.Le c :=
  ⟨le_trans h1.1 h2.1, le_trans h1.2.1 h2.2.1, listNatLe_trans h1.2.2.1 h2.2.2.1,
   listNatLe_trans h1.2.2.2.1 h2.2.2.2.1, le_trans h1.2.2.2.2.1 h2.2.2.2.2.1,
   le_trans h1.2.2.2.2.2 h2.2.2.2.2.2⟩

theorem VecNatSummary.le_of_ble {a b : VecNatSummary} (h : a.ble b = true) : a.Le b := by
  unfold VecNatSummary.ble at h
  simp only [Bool.and_eq_true] at h
  exact ⟨Nat.ble_eq.mp h.1.1.1.1.1, Nat.ble_eq.mp h.1.1.1.1.2,
    listNatLe_of_ble h.1.1.1.2, listNatLe_of_ble h.1.1.2,
    Nat.ble_eq.mp h.1.2, Nat.ble_eq.mp h.2⟩

/-- Pointwise max of two `VecNatSummary`s. -/
def VecNatSummary.max (a b : VecNatSummary) : VecNatSummary :=
  ⟨fastMax a.bits b.bits, fastMax a.width b.width,
   listNatZipMax a.degs b.degs, listNatZipMax a.tails b.tails,
   fastMax a.count b.count, fastMax a.tiers b.tiers⟩

theorem VecNatSummary.le_max_left (a b : VecNatSummary) : a.Le (VecNatSummary.max a b) :=
  ⟨le_fastMax_left _ _, le_fastMax_left _ _, listNatLe_zipMax_left _ _, listNatLe_zipMax_left _ _,
   le_fastMax_left _ _, le_fastMax_left _ _⟩

theorem VecNatSummary.le_max_right (a b : VecNatSummary) : b.Le (VecNatSummary.max a b) :=
  ⟨le_fastMax_right _ _, le_fastMax_right _ _, listNatLe_zipMax_right _ _, listNatLe_zipMax_right _ _,
   le_fastMax_right _ _, le_fastMax_right _ _⟩

/-- Tier-list invariant with exact bits `b`, per-variable `(w, degs, tails)`, per-tier `count ≤ m`,
`tiers ≤ n`, and `lead < 2^16`. -/
def VecNatListLe (l : List Tier) (b w : ℕ) (degs tails : List ℕ) (m n : ℕ) : Prop :=
  l.length ≤ n ∧
  ∀ t ∈ l, t.factor.bits ≤ b ∧ t.factor.lead < 2 ^ 16 ∧
    t.monos.length ≤ m ∧ ∀ a ∈ t.monos, VecNatMonoLe a w degs tails

/-- Per-variable exact-`Nat` polynomial invariant. -/
def VecNatPolLe (P : Pol) (s : VecNatSummary) : Prop :=
  VecNatListLe P.tiers s.bits s.width s.degs s.tails s.count s.tiers

theorem VecNatPolLe.mono_le {P : Pol} {a b : VecNatSummary} (h : VecNatPolLe P a) (hle : a.Le b) :
    VecNatPolLe P b :=
  ⟨le_trans h.1 hle.2.2.2.2.2, fun t ht =>
    let ⟨hb, hld, hl, hm⟩ := h.2 t ht
    ⟨le_trans hb hle.1, hld,
     le_trans hl hle.2.2.2.2.1, fun m hm' => (hm m hm').mono hle.2.1 hle.2.2.1 hle.2.2.2.1⟩⟩

theorem VecNatPolLe.mono_ble {P : Pol} {a b : VecNatSummary} (h : VecNatPolLe P a)
    (hble : a.ble b = true) : VecNatPolLe P b :=
  h.mono_le (VecNatSummary.le_of_ble hble)

theorem VecNatPolLe.of_eq {P Q : Pol} {s : VecNatSummary} (heq : P = Q) (h : VecNatPolLe Q s) :
    VecNatPolLe P s := heq ▸ h

theorem VecNatPolLe.of_keep {P : Pol} {s : VecNatSummary} (h : VecNatPolLe P s) :
    VecNatPolLe (QL.Named.keep P) s := h

theorem VecNatPolLe.of_proj2_eq {x y : BinaryTree × Pol} {s : VecNatSummary}
    (heq : x = y) (h : VecNatPolLe (proj2_p y) s) : VecNatPolLe (proj2_p x) s := heq ▸ h

theorem VecNatPolLe.toTightPolLe {P : Pol} {s : VecNatSummary} (h : VecNatPolLe P s) :
    TightPolLe P s.toPolSummary :=
  ⟨h.1, fun t ht =>
    let ⟨hb, _, hl, hm⟩ := h.2 t ht
    ⟨hb, hl, fun a ha => (hm a ha).toMonoLe⟩⟩

theorem VecNatPolLe.of_logPolLe {P : Pol} {ls : LogSummary} (h : LogPolLe P ls) :
    VecNatPolLe P (VecNatSummary.ofLogSummary ls) := by
  unfold VecNatSummary.ofLogSummary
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
    exact ⟨hb, h.2 t ht, hl, fun a ha =>
      ⟨(hm a ha).1, vecNatMonoShape_of_monoLe (hm a ha) (Nat.two_pow_pos ls.ed)⟩⟩

/-! ### Decidable Exact Checker (`checkVecNatPol` & `VecNatPolLe.of_check`) -/

def checkNatDeg (p : Power) (d : ℕ) : Bool :=
  if d == 0 then decide (p = 0) else Nat.ble p.deg d

def checkVecNatMonoShape : Monomial → List ℕ → List ℕ → Bool
  | [], _, _ => true
  | [p], _, tails => checkNatDeg p (tails.headD 0)
  | p :: q :: r, degs, tails =>
      checkNatDeg p (degs.headD 0) && checkVecNatMonoShape (q :: r) degs.tail tails.tail

def checkVecNatPol (P : Pol) (s : VecNatSummary) : Bool :=
  Nat.ble P.tiers.length s.tiers &&
  P.tiers.all fun t =>
    Nat.ble t.factor.bits s.bits &&
    decide (t.factor.lead < 2 ^ 16) &&
    Nat.ble t.monos.length s.count &&
    t.monos.all fun a => Nat.ble a.length s.width && checkVecNatMonoShape a s.degs s.tails

theorem natDegLe_of_check {p : Power} {d : ℕ} (h : checkNatDeg p d = true) : natDegLe p d := by
  unfold checkNatDeg at h
  unfold natDegLe
  by_cases hd : d = 0
  · simp only [hd, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h
    simp only [hd, ↓reduceIte]; exact h
  · simp only [beq_iff_eq, hd, ↓reduceIte] at h
    simp only [hd, ↓reduceIte]; exact Nat.ble_eq.mp h

theorem vecNatMonoShape_of_check : ∀ {a : Monomial} {ds ts : List ℕ},
    checkVecNatMonoShape a ds ts = true → VecNatMonoShape a ds ts
  | [], _, _, _ => trivial
  | [p], _, _, h => natDegLe_of_check h
  | p :: q :: r, _, _, h => by
    simp only [checkVecNatMonoShape, Bool.and_eq_true] at h
    exact ⟨natDegLe_of_check h.1, vecNatMonoShape_of_check h.2⟩

theorem VecNatPolLe.of_check {P : Pol} {s : VecNatSummary} (h : checkVecNatPol P s = true) :
    VecNatPolLe P s := by
  unfold checkVecNatPol at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  refine ⟨Nat.ble_eq.mp h.1, fun t ht => ?_⟩
  have h1 := h.2 t ht
  exact ⟨Nat.ble_eq.mp h1.1.1.1, h1.1.1.2, Nat.ble_eq.mp h1.1.2,
    fun a ha => ⟨Nat.ble_eq.mp (h1.2 a ha).1, vecNatMonoShape_of_check (h1.2 a ha).2⟩⟩

/-! ## 5. Exact `Pol.flat` / `Pol.top` / `Pol.val` Extraction Lemmas -/

theorem VecNatPolLe.flat_bits_le {P : Pol} {s : VecNatSummary} (h : VecNatPolLe P s) :
    P.flat.bits ≤ s.bits + 3 * s.tiers :=
  h.toTightPolLe.flat_bits_le

theorem VecNatPolLe.flat_deg_le {P : Pol} {s : VecNatSummary} (h : VecNatPolLe P s) :
    P.flat.deg ≤ s.maxDeg := by
  let dt := vnCloseTails s.width s.degs s.tails
  have htc : VecNatTailClosed s.width 0 dt.1 dt.2 := vnCloseTails_tailClosed _ _ _
  have hfold : ∀ (l : List Tier) (init : Tier),
      (∀ t ∈ l, ∀ a ∈ t.monos, VecNatMonoLe a s.width dt.1 dt.2) →
      (∀ a ∈ init.monos, VecNatMonoLe a s.width dt.1 dt.2) →
      ∀ a ∈ (l.foldr Tier.add init).monos, VecNatMonoLe a s.width dt.1 dt.2 := by
    intro l; induction l with
    | nil => intro init _ hi; exact hi
    | cons t r ih =>
      intro init hl hi
      exact vecNat_union_le (hl t (List.mem_cons_self ..))
        (ih init (fun u hu => hl u (List.mem_cons_of_mem t hu)) hi) htc
  have hflat : ∀ a ∈ P.flat.monos, VecNatMonoLe a s.width dt.1 dt.2 :=
    hfold P.rest P.first
      (fun t ht a ha => ((h.2 t (List.mem_cons_of_mem P.first ht)).2.2.2 a ha).closeTails)
      (fun a ha => ((h.2 P.first (List.mem_cons_self ..)).2.2.2 a ha).closeTails)
  unfold Tier.deg Tier.top
  have aux : ∀ A : List Monomial, (∀ a ∈ A, VecNatMonoLe a s.width dt.1 dt.2) →
      (A.map (·.sum.deg)).foldr Max.max 0 ≤ s.maxDeg := by
    intro A hA; induction A with
    | nil => simp
    | cons a r ih =>
      simp only [List.map_cons, List.foldr_cons]
      exact max_le (vecNatMonoShape_sum_deg_le (hA a (List.mem_cons_self ..)).2)
        (ih fun b hb => hA b (List.mem_cons_of_mem a hb))
  exact aux P.flat.monos hflat

theorem VecNatPolLe.flat_top_degAt_le {P : Pol} {s : VecNatSummary} (h : VecNatPolLe P s) (j : ℕ) :
    P.flat.top (·.degAt j) ≤ s.maxDeg :=
  le_trans (tier_top_degAt_le_deg P.flat j) h.flat_deg_le

theorem VecNatPolLe.top_headD_deg_le {P : Pol} {s : VecNatSummary} (h : VecNatPolLe P s) :
    P.top (fun a => (a.headD 0).deg) ≤ s.headDeg := by
  unfold Pol.top
  have aux : ∀ l : List Tier, (∀ t ∈ l, ∀ a ∈ t.monos, VecNatMonoShape a s.degs s.tails) →
      (l.map (·.top (fun a => (a.headD 0).deg))).foldr Max.max 0 ≤ s.headDeg := by
    intro l hl; induction l with
    | nil => simp
    | cons t r ih =>
      simp only [List.map_cons, List.foldr_cons]
      have ht : t.top (fun a => (a.headD 0).deg) ≤ s.headDeg := by
        unfold Tier.top
        have aux2 : ∀ A : List Monomial, (∀ a ∈ A, VecNatMonoShape a s.degs s.tails) →
            (A.map (fun a => (a.headD 0).deg)).foldr Max.max 0 ≤ s.headDeg := by
          intro A hA; induction A with
          | nil => simp
          | cons a r' iha =>
            simp only [List.map_cons, List.foldr_cons]
            exact max_le (vecNatMonoShape_headD_le (hA a (List.mem_cons_self ..)))
              (iha fun b hb => hA b (List.mem_cons_of_mem a hb))
        exact aux2 t.monos (hl t (List.mem_cons_self ..))
      exact max_le ht (ih fun u hu => hl u (List.mem_cons_of_mem t hu))
  exact aux P.tiers (fun t ht a ha => ((h.2 t ht).2.2.2 a ha).2)

theorem VecNatPolLe.val_E_le {P : Pol} {s : VecNatSummary} (h : VecNatPolLe P s) :
    (P.tiers.map fun t => Max.max t.factor.exp t.deg).foldr Max.max 0 ≤
      Max.max s.bits s.maxDeg := by
  let dt := vnCloseTails s.width s.degs s.tails
  have aux : ∀ l : List Tier,
      (∀ t ∈ l, t.factor.bits ≤ s.bits ∧ ∀ a ∈ t.monos, VecNatMonoLe a s.width dt.1 dt.2) →
      (l.map fun t => Max.max t.factor.exp t.deg).foldr Max.max 0 ≤ Max.max s.bits s.maxDeg := by
    intro l hl; induction l with
    | nil => simp
    | cons t r ih =>
      simp only [List.map_cons, List.foldr_cons]
      let ⟨htb, htm⟩ := hl t (List.mem_cons_self ..)
      have hexp : t.factor.exp ≤ s.bits := by
        have : t.factor.exp ≤ t.factor.bits := by unfold Factor.bits; omega
        omega
      have hdeg : t.deg ≤ s.maxDeg := by
        unfold Tier.deg Tier.top
        have aux2 : ∀ A : List Monomial, (∀ a ∈ A, VecNatMonoLe a s.width dt.1 dt.2) →
            (A.map (·.sum.deg)).foldr Max.max 0 ≤ s.maxDeg := by
          intro A hA; induction A with
          | nil => simp
          | cons a r' iha =>
            simp only [List.map_cons, List.foldr_cons]
            exact max_le (vecNatMonoShape_sum_deg_le (hA a (List.mem_cons_self ..)).2)
              (iha fun b hb => hA b (List.mem_cons_of_mem a hb))
        exact aux2 t.monos htm
      have := ih fun u hu => hl u (List.mem_cons_of_mem t hu)
      omega
  exact aux P.tiers (fun t ht => ⟨(h.2 t ht).1, fun a ha => ((h.2 t ht).2.2.2 a ha).closeTails⟩)

theorem VecNatPolLe.td_enc_pol_val_list_le {P : Pol} {s : VecNatSummary} (h : VecNatPolLe P s) :
    treeDepth (QL.enc (P.tiers.map fun t => (t.factor.lead + 1, t.factor.exp, t.monos.map pol_spread))) ≤
      s.tiers + max 19 (max (s.bits.size + 3) (s.count + s.maxCoordDeg.size + 13)) := by
  have hlist := td_enc_list
    (xs := P.tiers.map fun t => (t.factor.lead + 1, t.factor.exp, t.monos.map pol_spread))
    (B := max 19 (max (s.bits.size + 3) (s.count + s.maxCoordDeg.size + 13))) (by
      intro y hy
      rcases List.mem_map.mp hy with ⟨t, ht, rfl⟩
      let ⟨htb, hld, htl, htm⟩ := h.2 t ht
      have hlead : treeDepth (QL.enc (t.factor.lead + 1)) ≤ 18 := by
        have hle : t.factor.lead + 1 ≤ 2 ^ 16 := hld
        have hsz : (t.factor.lead + 1).size ≤ 17 :=
          le_trans (Nat.size_le_size hle) (size_two_pow_le 16)
        exact td_enc_nat_of_size hsz
      have hexp : treeDepth (QL.enc t.factor.exp) ≤ s.bits.size + 1 := by
        have he : t.factor.exp ≤ s.bits := by
          have : t.factor.exp ≤ t.factor.bits := by unfold Factor.bits; omega
          omega
        exact td_enc_nat_of_le he
      have hmonos : treeDepth (QL.enc (t.monos.map pol_spread)) ≤ s.count + s.maxCoordDeg.size + 11 := by
        have hm1 := td_enc_list (xs := t.monos.map pol_spread) (B := s.maxCoordDeg.size + 11) (by
          intro z hz
          rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
          let ⟨hlen, hmem⟩ := pol_spread_le a (htm a ha).toMonoLe
          have hl1 := td_enc_list (xs := pol_spread a) (B := s.maxCoordDeg.size + 1) (fun x hx =>
            td_enc_nat_of_le (hmem x hx))
          omega)
        have hmlen : (t.monos.map pol_spread).length ≤ s.count := by rw [List.length_map]; exact htl
        omega
      have hp1 := td_enc_prod hexp hmonos
      have hp2 := td_enc_prod hlead hp1
      omega)
  have hlen : (P.tiers.map fun t => (t.factor.lead + 1, t.factor.exp, t.monos.map pol_spread)).length ≤ s.tiers := by
    rw [List.length_map]; exact h.1
  omega

theorem VecNatPolLe.leafCount_pol_val_list_le {P : Pol} {s : VecNatSummary} (h : VecNatPolLe P s) :
    QL.leafCount (P.tiers.map fun t => (t.factor.lead + 1, t.factor.exp, t.monos.map pol_spread)) ≤
      2 ^ (s.tiers + max 19 (max (s.bits.size + 3) (s.count + s.maxCoordDeg.size + 13))) :=
  treeSize_le_two_pow_of_depth h.td_enc_pol_val_list_le

/-! ## 6. `Pol.sum` and All Exact-`Nat` `Pol` Transfer Lemmas -/

private theorem vecNat_cede {P Q : Tier} {b w : ℕ} {degs tails : List ℕ} {m : ℕ}
    (hP : P.factor.bits ≤ b ∧ P.factor.lead < 2 ^ 16 ∧ P.monos.length ≤ m ∧ ∀ a ∈ P.monos, VecNatMonoLe a w degs tails)
    (hQ : Q.factor.bits ≤ b ∧ Q.factor.lead < 2 ^ 16 ∧ Q.monos.length ≤ m ∧ ∀ a ∈ Q.monos, VecNatMonoLe a w degs tails) :
    ((P.cede Q).1.factor.bits ≤ b + 3 ∧ (P.cede Q).1.factor.lead < 2 ^ 16 ∧
      (P.cede Q).1.monos.length ≤ m ∧ ∀ a ∈ (P.cede Q).1.monos, VecNatMonoLe a w degs tails) ∧
    ((P.cede Q).2.factor.bits ≤ b + 3 ∧ (P.cede Q).2.factor.lead < 2 ^ 16 ∧
      (P.cede Q).2.monos.length ≤ m ∧ ∀ a ∈ (P.cede Q).2.monos, VecNatMonoLe a w degs tails) := by
  unfold Tier.cede; dsimp only
  split
  · dsimp only
    exact ⟨⟨by omega, hP.2.1, hP.2.2.1, hP.2.2.2⟩, ⟨by omega, hQ.2.1, hQ.2.2.1, hQ.2.2.2⟩⟩
  · dsimp only
    have hadd := factor_bits_add_le Q.factor P.factor
    exact ⟨⟨by omega, hP.2.1, le_trans (List.length_filter_le _ _) hP.2.2.1,
      fun a ha => hP.2.2.2 a (List.mem_filter.mp ha).1⟩,
     ⟨by omega, factor_add_lead_lt _ _, hQ.2.2.1, hQ.2.2.2⟩⟩

private theorem vecNat_put (θ : ℕ) : ∀ (r : List Tier) (b w : ℕ) (degs tails : List ℕ) (m : ℕ),
    VecNatTailClosed w 0 degs tails →
    (∀ s ∈ r, s.factor.bits ≤ b ∧ s.factor.lead < 2 ^ 16 ∧ s.monos.length ≤ Max.max m 256 ∧ ∀ a ∈ s.monos, VecNatMonoLe a w degs tails) →
    ∀ t : Tier, (t.factor.bits ≤ b ∧ t.factor.lead < 2 ^ 16 ∧ t.monos.length ≤ Max.max m 256 ∧ ∀ a ∈ t.monos, VecNatMonoLe a w degs tails) →
    (Pol.put θ t r).length ≤ r.length + 1 ∧
    ∀ s ∈ Pol.put θ t r, s.factor.bits ≤ b + 3 * r.length + 3 ∧ s.factor.lead < 2 ^ 16 ∧
      s.monos.length ≤ Max.max m 256 ∧ ∀ a ∈ s.monos, VecNatMonoLe a w degs tails := by
  intro r; induction r with
  | nil =>
    intro b w degs tails m _ _ t ht
    refine ⟨by simp [Pol.put], fun s hs => ?_⟩
    simp only [Pol.put, List.mem_singleton] at hs; subst hs
    exact ⟨by omega, ht.2.1, ht.2.2.1, ht.2.2.2⟩
  | cons s tl ih =>
    intro b w degs tails m htc hr t ht
    have hs := hr s (List.mem_cons_self ..)
    have htl : ∀ x ∈ tl, x.factor.bits ≤ b + 3 ∧ x.factor.lead < 2 ^ 16 ∧ x.monos.length ≤ Max.max m 256 ∧ ∀ a ∈ x.monos, VecNatMonoLe a w degs tails :=
      fun x hx => let ⟨h1, h2, h3, h4⟩ := hr x (List.mem_cons_of_mem s hx); ⟨by omega, h2, h3, h4⟩
    rw [Pol.put_equation]
    by_cases hnear : Pol.near θ s t = true
    · rw [ite_eq_left hnear]
      refine ⟨by simp, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxr
      · have hfb := factor_bits_add_le s.factor t.factor
        exact ⟨by simp only [Tier.add]; omega, factor_add_lead_lt _ _,
          le_trans (length_union_le_256 s.monos t.monos) (le_max_right _ _),
          vecNat_union_le hs.2.2.2 ht.2.2.2 htc⟩
      · let ⟨h1, h2, h3, h4⟩ := hr x (List.mem_cons_of_mem s hxr)
        exact ⟨by omega, h2, h3, h4⟩
    · rw [ite_eq_right hnear]
      by_cases hb : s.bits ≤ t.bits
      · rw [ite_eq_left hb]
        let ⟨hc1, hc2⟩ := vecNat_cede hs ht
        let ⟨hlen, hrec⟩ := ih (b + 3) w degs tails m htc htl (s.cede t).2 hc2
        refine ⟨by simp only [List.length_cons]; omega, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact ⟨by simp only [List.length_cons]; omega, hc1.2.1, hc1.2.2.1, hc1.2.2.2⟩
        · let ⟨h1, h2, h3, h4⟩ := hrec x hxr
          exact ⟨by simp only [List.length_cons]; omega, h2, h3, h4⟩
      · rw [ite_eq_right hb]
        let ⟨hc1, hc2⟩ := vecNat_cede ht hs
        let ⟨hlen, hrec⟩ := ih (b + 3) w degs tails m htc htl (t.cede s).1 hc1
        refine ⟨by simp only [List.length_cons, Prod.swap]; omega, fun x hx => ?_⟩
        simp only [Prod.swap] at hx
        rcases List.mem_cons.mp hx with rfl | hxr
        · exact ⟨by simp only [List.length_cons]; omega, hc2.2.1, hc2.2.2.1, hc2.2.2.2⟩
        · let ⟨h1, h2, h3, h4⟩ := hrec x hxr
          exact ⟨by simp only [List.length_cons]; omega, h2, h3, h4⟩

private theorem vecNat_foldr_put (θ : ℕ) : ∀ (l : List Tier) (b w : ℕ) (degs tails : List ℕ) (m n : ℕ),
    VecNatTailClosed w 0 degs tails →
    VecNatListLe l b w degs tails (Max.max m 256) n →
    VecNatListLe (l.foldr (Pol.put θ) []) (b + 3 * (n * n)) w degs tails (Max.max m 256) n := by
  intro l; induction l with
  | nil => intro b w degs tails m n _ _; exact ⟨Nat.zero_le _, fun _ h => by cases h⟩
  | cons t r ih =>
    intro b w degs tails m n htc hl
    have hn : 1 ≤ n := by have := hl.1; simp at this; omega
    have hr : VecNatListLe r b w degs tails (Max.max m 256) (n - 1) :=
      ⟨by have := hl.1; simp at this; omega, fun s hs => hl.2 s (List.mem_cons_of_mem t hs)⟩
    have hrec := ih b w degs tails m (n - 1) htc hr
    have hrec_len : (r.foldr (Pol.put θ) []).length ≤ n - 1 := hrec.1
    have ht0 := hl.2 t (List.mem_cons_self ..)
    have ht' : t.factor.bits ≤ b + 3 * ((n - 1) * (n - 1)) ∧ t.factor.lead < 2 ^ 16 ∧
        t.monos.length ≤ Max.max m 256 ∧ ∀ a ∈ t.monos, VecNatMonoLe a w degs tails :=
      ⟨by omega, ht0.2.1, ht0.2.2.1, ht0.2.2.2⟩
    let ⟨hplen, hp⟩ := vecNat_put θ (r.foldr (Pol.put θ) []) (b + 3 * ((n - 1) * (n - 1))) w degs tails m htc hrec.2 t ht'
    refine ⟨by simp only [List.foldr_cons]; omega, fun s hs => ?_⟩
    simp only [List.foldr_cons] at hs
    let ⟨h1, h2, h3, h4⟩ := hp s hs
    have hsq : (n - 1) * (n - 1) + (n - 1) + 1 ≤ n * n := by
      rcases n with _ | k
      · omega
      · simp only [Nat.add_sub_cancel]; nlinarith
    exact ⟨by omega, h2, h3, h4⟩

private theorem vecNat_foldr_add : ∀ (l : List Tier) (b w : ℕ) (degs tails : List ℕ),
    VecNatTailClosed w 0 degs tails →
    (∀ s ∈ l, s.factor.bits ≤ b ∧ s.factor.lead < 2 ^ 16 ∧ ∀ a ∈ s.monos, VecNatMonoLe a w degs tails) →
    (l.foldr Tier.add ⟨1, []⟩).factor.bits ≤ b + 3 * l.length ∧
    (l.foldr Tier.add ⟨1, []⟩).factor.lead < 2 ^ 16 ∧
    (l.foldr Tier.add ⟨1, []⟩).monos.length ≤ 256 ∧
    ∀ a ∈ (l.foldr Tier.add ⟨1, []⟩).monos, VecNatMonoLe a w degs tails := by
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
      vecNat_union_le ht.2.2 hr.2.2.2 htc⟩

private theorem vecNat_join : ∀ (ts : List ℕ) (l : List Tier) (b w : ℕ) (degs tails : List ℕ) (m n : ℕ),
    VecNatTailClosed w 0 degs tails →
    VecNatListLe l b w degs tails (Max.max m 256) n →
    VecNatListLe (Pol.join l ts) (b + ts.length * (3 * (n * n)) + 3 * n) w degs tails (Max.max m 256) 3 := by
  intro ts; induction ts with
  | nil =>
    intro l b w degs tails m n htc hl
    have hf := vecNat_foldr_add l b w degs tails htc (fun t ht => ⟨(hl.2 t ht).1, (hl.2 t ht).2.1, (hl.2 t ht).2.2.2⟩)
    refine ⟨by simp [Pol.join], fun s hs => ?_⟩
    simp only [Pol.join, List.mem_singleton] at hs; subst hs
    exact ⟨by have := hl.1; simp only [List.length_nil]; omega, hf.2.1, le_trans hf.2.2.1 (le_max_right _ _), hf.2.2.2⟩
  | cons θ r ih =>
    intro l b w degs tails m n htc hl
    simp only [Pol.join]
    have hp := vecNat_foldr_put θ l b w degs tails m n htc hl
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

theorem VecNatPolLe.of_sum {l : List Tier} {b w : ℕ} {degs tails : List ℕ} {m n : ℕ}
    (htc : VecNatTailClosed w 0 degs tails)
    (hl : VecNatListLe l b w degs tails m n) :
    VecNatPolLe (Pol.sum l) ⟨sumBits b n, w, degs, tails, fastMax m 256, 3⟩ := by
  have hl' : VecNatListLe l b w degs tails (Max.max m 256) n :=
    ⟨hl.1, fun t ht => let ⟨h1, h2, h3, h4⟩ := hl.2 t ht; ⟨h1, h2, le_trans h3 (le_max_left _ _), h4⟩⟩
  have h10 : (1 : Factor).bits = 0 := by decide
  have hnil : VecNatPolLe (Pol.one 1 []) ⟨sumBits b n, w, degs, tails, fastMax m 256, 3⟩ := by
    refine ⟨by simp [Pol.tiers, Pol.one], fun s hs => ?_⟩
    simp only [Pol.tiers, Pol.one, List.mem_singleton] at hs; subst hs
    exact ⟨by simp [h10], factor_one_lead_lt, by simp, fun _ h => by cases h⟩
  have hfin : ∀ xs, VecNatListLe xs (sumBits b n) w degs tails (Max.max m 256) 3 →
      VecNatPolLe (match xs with | [] => Pol.one 1 [] | t :: r => ⟨t, r⟩)
        ⟨sumBits b n, w, degs, tails, fastMax m 256, 3⟩ := by
    intro xs hxs
    cases xs with
    | nil => exact hnil
    | cons t r =>
      refine ⟨hxs.1, fun s hs => ?_⟩
      let ⟨h1, h2, h3, h4⟩ := hxs.2 s hs
      exact ⟨h1, h2, by rw [fastMax_eq_max]; exact h3, h4⟩
  cases l with
  | nil =>
    have hj := vecNat_join [1, 2, 4, 16, 256] [] b w degs tails m n htc hl'
    exact hfin _ ⟨hj.1, fun s hs => let ⟨h1, h2, h3, h4⟩ := hj.2 s hs; ⟨by simp [sumBits] at h1 ⊢; omega, h2, h3, h4⟩⟩
  | cons t0 r0 =>
    cases r0 with
    | nil =>
      change VecNatPolLe ⟨t0, []⟩ _
      refine ⟨by simp [Pol.tiers], fun s hs => ?_⟩
      let ⟨h1, h2, h3, h4⟩ := hl'.2 s hs
      exact ⟨by dsimp only; unfold sumBits; omega, h2, by rw [fastMax_eq_max]; exact h3, h4⟩
    | cons t1 r1 =>
      have hj := vecNat_join [1, 2, 4, 16, 256] (t0 :: t1 :: r1) b w degs tails m n htc hl'
      exact hfin _ ⟨hj.1, fun s hs => let ⟨h1, h2, h3, h4⟩ := hj.2 s hs; ⟨by simp [sumBits] at h1 ⊢; omega, h2, h3, h4⟩⟩

/-! ### `add`, `max`, `mul`, `min`, `ite`, `shift`, `side`, `sumHead` -/

def vnAddCap (s t : VecNatSummary) : VecNatSummary :=
  let w := fastMax s.width t.width
  let dt := vnCloseTails w (listNatZipMax s.degs t.degs) (listNatZipMax s.tails t.tails)
  ⟨sumBits (fastMax s.bits t.bits) (Nat.add s.tiers t.tiers),
   w, dt.1, dt.2, fastMax (fastMax s.count t.count) 256, 3⟩

theorem VecNatPolLe.of_add {P Q : Pol} {s t : VecNatSummary}
    (hP : VecNatPolLe P s) (hQ : VecNatPolLe Q t) :
    VecNatPolLe (P.add Q) (vnAddCap s t) := by
  let w := fastMax s.width t.width
  let dt := vnCloseTails w (listNatZipMax s.degs t.degs) (listNatZipMax s.tails t.tails)
  have hl : VecNatListLe (P.tiers ++ Q.tiers) (fastMax s.bits t.bits) w dt.1 dt.2
      (fastMax s.count t.count) (Nat.add s.tiers t.tiers) := by
    refine ⟨by simp only [List.length_append, Nat.add_eq]; exact Nat.add_le_add hP.1 hQ.1, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hxP | hxQ
    · let ⟨hb, hld, hlen, hm⟩ := hP.2 x hxP
      exact ⟨le_trans hb (le_fastMax_left _ _), hld,
        le_trans hlen (le_fastMax_left _ _), fun a ha =>
        ((hm a ha).mono (le_fastMax_left _ _) (listNatLe_zipMax_left _ _) (listNatLe_zipMax_left _ _)).closeTails⟩
    · let ⟨hb, hld, hlen, hm⟩ := hQ.2 x hxQ
      exact ⟨le_trans hb (le_fastMax_right _ _), hld,
        le_trans hlen (le_fastMax_right _ _), fun a ha =>
        ((hm a ha).mono (le_fastMax_right _ _) (listNatLe_zipMax_right _ _) (listNatLe_zipMax_right _ _)).closeTails⟩
  exact VecNatPolLe.of_sum (vnCloseTails_tailClosed _ _ _) hl

def vnMaxCap (s t : VecNatSummary) : VecNatSummary :=
  let w := fastMax s.width t.width
  let dt := vnCloseTails w (listNatZipMax s.degs t.degs) (listNatZipMax s.tails t.tails)
  ⟨sumBits (Nat.add (fastMax s.bits t.bits) 2) (Nat.add s.tiers t.tiers),
   w, dt.1, dt.2, fastMax (fastMax s.count t.count) 256, 3⟩

private theorem vecNat_pair : ∀ (l2 l1 : List Tier) (b w : ℕ) (degs tails : List ℕ) (m : ℕ),
    VecNatTailClosed w 0 degs tails →
    (∀ t ∈ l1, t.factor.bits ≤ b ∧ t.factor.lead < 2 ^ 16 ∧ t.monos.length ≤ m ∧ ∀ a ∈ t.monos, VecNatMonoLe a w degs tails) →
    (∀ t ∈ l2, t.factor.bits ≤ b ∧ t.factor.lead < 2 ^ 16 ∧ t.monos.length ≤ m ∧ ∀ a ∈ t.monos, VecNatMonoLe a w degs tails) →
    (Pol.pair l1 l2).length ≤ l1.length + l2.length ∧
    ∀ t ∈ Pol.pair l1 l2, t.factor.bits ≤ b + 2 ∧ t.factor.lead < 2 ^ 16 ∧
      t.monos.length ≤ fastMax m 256 ∧ ∀ a ∈ t.monos, VecNatMonoLe a w degs tails := by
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
          x.monos.length ≤ m ∧ ∀ a ∈ x.monos, VecNatMonoLe a w degs tails :=
        fun x hx => h1 x (List.mem_of_mem_erase hx)
      have hrec := ih (l1.erase s) b w degs tails m htc h1_er hr
      have hfb := factor_bits_max_le s.factor t.factor
      have her : (l1.erase s).length ≤ l1.length := List.length_erase_le
      refine ⟨by simp only [List.length_cons]; omega, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact ⟨by simp only [Tier.max]; omega, factor_max_lead_lt _ _,
          le_trans (length_union_le_256 s.monos t.monos) (le_fastMax_right _ _),
          vecNat_union_le hs.2.2.2 ht.2.2.2 htc⟩
      · exact hrec.2 x hxr

theorem VecNatPolLe.of_max {P Q : Pol} {s t : VecNatSummary}
    (hP : VecNatPolLe P s) (hQ : VecNatPolLe Q t) :
    VecNatPolLe (P.max Q) (vnMaxCap s t) := by
  let w := fastMax s.width t.width
  let dt := vnCloseTails w (listNatZipMax s.degs t.degs) (listNatZipMax s.tails t.tails)
  have h1 : ∀ x ∈ P.tiers, x.factor.bits ≤ fastMax s.bits t.bits ∧ x.factor.lead < 2 ^ 16 ∧
      x.monos.length ≤ fastMax s.count t.count ∧ ∀ a ∈ x.monos, VecNatMonoLe a w dt.1 dt.2 := by
    intro x hx; let ⟨hb, hld, hlen, hm⟩ := hP.2 x hx
    exact ⟨le_trans hb (le_fastMax_left _ _), hld,
      le_trans hlen (le_fastMax_left _ _), fun a ha =>
      ((hm a ha).mono (le_fastMax_left _ _) (listNatLe_zipMax_left _ _) (listNatLe_zipMax_left _ _)).closeTails⟩
  have h2 : ∀ x ∈ Q.tiers, x.factor.bits ≤ fastMax s.bits t.bits ∧ x.factor.lead < 2 ^ 16 ∧
      x.monos.length ≤ fastMax s.count t.count ∧ ∀ a ∈ x.monos, VecNatMonoLe a w dt.1 dt.2 := by
    intro x hx; let ⟨hb, hld, hlen, hm⟩ := hQ.2 x hx
    exact ⟨le_trans hb (le_fastMax_right _ _), hld,
      le_trans hlen (le_fastMax_right _ _), fun a ha =>
      ((hm a ha).mono (le_fastMax_right _ _) (listNatLe_zipMax_right _ _) (listNatLe_zipMax_right _ _)).closeTails⟩
  have hp := vecNat_pair Q.tiers P.tiers (fastMax s.bits t.bits) w dt.1 dt.2 (fastMax s.count t.count)
    (vnCloseTails_tailClosed _ _ _) h1 h2
  have hl : VecNatListLe (Pol.pair P.tiers Q.tiers) (Nat.add (fastMax s.bits t.bits) 2) w dt.1 dt.2
      (fastMax (fastMax s.count t.count) 256) (Nat.add s.tiers t.tiers) :=
    ⟨by simp only [Nat.add_eq]; exact le_trans hp.1 (Nat.add_le_add hP.1 hQ.1),
     fun x hx => let ⟨a, b, c, d⟩ := hp.2 x hx; ⟨by simp only [Nat.add_eq]; omega, b, c, d⟩⟩
  have hsum := VecNatPolLe.of_sum (vnCloseTails_tailClosed _ _ _) hl
  exact hsum.mono_le ⟨le_refl _, le_refl _, listNatLe_refl _, listNatLe_refl _,
    by simp only [vnMaxCap, fastMax_eq_max]; omega, le_refl _⟩

def vnMulCap (s t : VecNatSummary) : VecNatSummary :=
  let w := fastMax s.width t.width
  let dt := vnMulVecs w s.degs s.tails t.degs t.tails
  ⟨sumBits (Nat.add (Nat.add s.bits t.bits) 2) (Nat.mul s.tiers t.tiers),
   w, dt.1, dt.2, fastMax (fastMax s.count t.count) 256, 3⟩

theorem VecNatPolLe.of_mul {P Q : Pol} {s t : VecNatSummary}
    (hP : VecNatPolLe P s) (hQ : VecNatPolLe Q t) :
    VecNatPolLe (P.mul Q) (vnMulCap s t) := by
  let w := fastMax s.width t.width
  let dt := vnMulVecs w s.degs s.tails t.degs t.tails
  have hl : VecNatListLe (P.tiers.flatMap fun x => Q.tiers.map x.mul)
      (Nat.add (Nat.add s.bits t.bits) 2) w dt.1 dt.2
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
      exact ⟨by simp only [Tier.mul, Nat.add_eq]; omega, factor_mul_lead_lt _ _,
        by simp only [Tier.mul, fastMax_eq_max]; omega,
        vecNat_products_le ham hbm⟩
  have hsum := VecNatPolLe.of_sum (vnMulVecs_tailClosed _ _ _ _ _) hl
  exact hsum.mono_le ⟨le_refl _, le_refl _, listNatLe_refl _, listNatLe_refl _,
    by simp only [vnMulCap, fastMax_eq_max]; omega, le_refl _⟩

theorem VecNatPolLe.of_min {P Q : Pol} {s t : VecNatSummary}
    (hP : VecNatPolLe P s) (hQ : VecNatPolLe Q t) :
    VecNatPolLe (P.min Q) (VecNatSummary.max s t) := by
  unfold Pol.min; split
  · exact hP.mono_le (VecNatSummary.le_max_left s t)
  · exact hQ.mono_le (VecNatSummary.le_max_right s t)

theorem VecNatPolLe.of_ite {c : Prop} [Decidable c] {P Q : Pol} {s t : VecNatSummary}
    (hP : VecNatPolLe P s) (hQ : VecNatPolLe Q t) :
    VecNatPolLe (if c then P else Q) (VecNatSummary.max s t) := by
  split
  · exact hP.mono_le (VecNatSummary.le_max_left s t)
  · exact hQ.mono_le (VecNatSummary.le_max_right s t)

def vnShiftCap (s : VecNatSummary) : VecNatSummary :=
  ⟨s.bits, Nat.add s.width 1,
   match s.degs with | [] => [] | _ => 0 :: s.degs,
   match s.tails with | [] => [] | _ => 0 :: s.tails,
   s.count, s.tiers⟩

theorem VecNatPolLe.of_shift {P : Pol} {s : VecNatSummary} (hP : VecNatPolLe P s) :
    VecNatPolLe P.shift (vnShiftCap s) := by
  have htiers : P.shift.tiers = P.tiers.map Tier.shift := rfl
  refine ⟨by rw [htiers, List.length_map]; exact hP.1, fun t ht => ?_⟩
  rw [htiers] at ht
  rcases List.mem_map.mp ht with ⟨x, hx, rfl⟩
  let ⟨hxb, hld, hxl, hxm⟩ := hP.2 x hx
  refine ⟨hxb, hld, by dsimp only [vnShiftCap, Tier.shift]; rw [List.length_map]; exact hxl, fun a ha => ?_⟩
  rcases List.mem_map.mp ha with ⟨m, hm, rfl⟩
  let ⟨hmw, hms⟩ := hxm m hm
  cases m with
  | nil =>
    refine ⟨by dsimp only [vnShiftCap]; simp only [List.length_singleton, Nat.add_eq]; omega, ?_⟩
    exact natDegLe_zero _
  | cons p pr =>
    refine ⟨by dsimp only [vnShiftCap]; simp only [List.length_cons, Nat.add_eq] at hmw ⊢; omega, ?_⟩
    dsimp only [vnShiftCap]
    have h0 : natDegLe (0 : Power) ((match s.degs with | [] => [] | _ => 0 :: s.degs).headD 0) :=
      natDegLe_zero _
    have hdt : (match s.degs with | [] => [] | _ => 0 :: s.degs).tail = s.degs := by
      cases s.degs <;> rfl
    have htt : (match s.tails with | [] => [] | _ => 0 :: s.tails).tail = s.tails := by
      cases s.tails <;> rfl
    exact ⟨h0, by rw [hdt, htt]; exact hms⟩

def vnSideCap (s : VecNatSummary) : VecNatSummary :=
  let dt := vnCloseTails s.width s.degs.tail
    (match s.tails with | [] => [] | [t0] => [t0] | t0 :: t1 :: tr => fastMax t0 t1 :: tr)
  ⟨Nat.add (Nat.add s.bits s.headDeg) 2, s.width, dt.1, dt.2, 256, s.tiers⟩

private theorem vecNat_side_helper {f : Monomial → List Monomial} {P : Pol} {s : VecNatSummary}
    (hP : VecNatPolLe P s)
    (hf : ∀ a, VecNatMonoLe a s.width s.degs s.tails →
      ∀ b ∈ f a, VecNatMonoLe b s.width (vnSideCap s).degs (vnSideCap s).tails) :
    VecNatPolLe (P.side f) (vnSideCap s) := by
  have htiers : (P.side f).tiers = P.tiers.map (Tier.side f) := rfl
  refine ⟨by rw [htiers, List.length_map]; exact hP.1, fun t ht => ?_⟩
  rw [htiers] at ht
  rcases List.mem_map.mp ht with ⟨x, hx, rfl⟩
  let ⟨hxb, _, _, hxm⟩ := hP.2 x hx
  have hfm := factor_bits_mul_le x.factor ⟨0, x.top Tier.whole⟩
  have h0 : (Factor.mk 0 (x.top Tier.whole)).bits = x.top Tier.whole := by simp [Factor.bits]
  have htw : x.top Tier.whole ≤ s.headDeg := by
    unfold Tier.top
    have aux : ∀ A : List Monomial, (∀ a ∈ A, VecNatMonoShape a s.degs s.tails) →
        (A.map Tier.whole).foldr Max.max 0 ≤ s.headDeg := by
      intro A hA; induction A with
      | nil => simp
      | cons a r ih =>
        simp only [List.map_cons, List.foldr_cons]
        have ha : Tier.whole a ≤ s.headDeg := by
          cases a with
          | nil => simp [Tier.whole]
          | cons p pr =>
            cases pr with
            | nil =>
              exact le_trans (natDegLe_deg_le (hA _ (List.mem_cons_self ..))) (le_fastMax_right _ _)
            | cons _ _ => simp [Tier.whole]
        exact max_le ha (ih fun b hb => hA b (List.mem_cons_of_mem a hb))
    exact aux x.monos (fun a ha => (hxm a ha).2)
  have hpr : ∀ b ∈ prune (x.monos.flatMap f), VecNatMonoLe b s.width (vnSideCap s).degs (vnSideCap s).tails :=
    vecNat_prune_le (fun b hb => by
      rcases List.mem_flatMap.mp hb with ⟨a, ha, hba⟩
      exact hf a (hxm a ha) b hba) (vnCloseTails_tailClosed _ _ _)
  exact ⟨by simp only [Tier.side, vnSideCap, Nat.add_eq]; omega, factor_mul_lead_lt _ _, length_prune_le_256 _, hpr⟩

theorem VecNatPolLe.of_side_low {P : Pol} {s : VecNatSummary} (hP : VecNatPolLe P s) :
    VecNatPolLe (P.side Tier.low) (vnSideCap s) :=
  vecNat_side_helper hP fun a ha b hb => by
    let dtRaw : List ℕ × List ℕ :=
      (s.degs.tail, match s.tails with | [] => [] | [t0] => [t0] | t0 :: t1 :: tr => fastMax t0 t1 :: tr)
    have hraw : VecNatMonoLe b s.width dtRaw.1 dtRaw.2 := by
      rcases a with _ | ⟨x, _ | ⟨y, r⟩⟩
      · simp [Tier.low] at hb
      · simp [Tier.low] at hb; subst hb
        refine ⟨ha.1, ?_⟩
        show natDegLe x (dtRaw.2.headD 0)
        dsimp only [dtRaw]
        cases ht : s.tails with
        | nil => rw [ht] at ha; exact ha.2
        | cons t0 tr =>
          cases tr with
          | nil => rw [ht] at ha; exact ha.2
          | cons t1 tr' =>
            rw [ht] at ha
            exact natDegLe_mono ha.2 (le_fastMax_left _ _)
      · simp [Tier.low] at hb; rcases hb with ⟨_, rfl⟩
        refine ⟨by have := ha.1; simp at this ⊢; omega, ?_⟩
        have htl : listNatLe s.tails.tail dtRaw.2 := by
          dsimp only [dtRaw]
          cases s.tails with
          | nil => trivial
          | cons t0 tr =>
            cases tr with
            | nil => trivial
            | cons t1 tr' => exact ⟨le_fastMax_right _ _, listNatLe_refl _⟩
        exact ha.2.2.mono (listNatLe_refl _) htl
    exact hraw.closeTails

theorem VecNatPolLe.of_side_high {P : Pol} {s : VecNatSummary} (hP : VecNatPolLe P s) :
    VecNatPolLe (P.side Tier.high) (vnSideCap s) :=
  vecNat_side_helper hP fun a ha b hb => by
    let dtRaw : List ℕ × List ℕ :=
      (s.degs.tail, match s.tails with | [] => [] | [t0] => [t0] | t0 :: t1 :: tr => fastMax t0 t1 :: tr)
    have hraw : VecNatMonoLe b s.width dtRaw.1 dtRaw.2 := by
      rcases a with _ | ⟨x, _ | ⟨y, r⟩⟩
      · simp [Tier.high] at hb
      · simp [Tier.high] at hb
      · simp [Tier.high] at hb; rcases hb with ⟨_, rfl⟩
        refine ⟨by have := ha.1; simp at this ⊢; omega, ?_⟩
        have htl : listNatLe s.tails.tail dtRaw.2 := by
          dsimp only [dtRaw]
          cases s.tails with
          | nil => trivial
          | cons t0 tr =>
            cases tr with
            | nil => trivial
            | cons t1 tr' => exact ⟨le_fastMax_right _ _, listNatLe_refl _⟩
        exact ha.2.2.mono (listNatLe_refl _) htl
    exact hraw.closeTails

def vnSumHeadCap (s : VecNatSummary) : VecNatSummary :=
  let w := fastMax s.width 2
  let h0 := fastMax (fastMax (s.degs.headD 0) (s.tails.headD 0)) 1
  let degs0 := h0 :: s.degs.tail
  let tails0 := match s.tails with
    | [] => []
    | [t0] => [t0, t0]
    | t0 :: t1 :: tr => t0 :: fastMax t0 t1 :: tr
  let dt := vnCloseTails w degs0 tails0
  ⟨Nat.add (Nat.add s.bits (Nat.add (fastSizeWide (Nat.add s.count 1)) 3)) s.headDeg,
   w, dt.1, dt.2, 256, s.tiers⟩

theorem VecNatPolLe.of_sumHead {P : Pol} {s : VecNatSummary} (hP : VecNatPolLe P s) :
    VecNatPolLe P.sumHead (vnSumHeadCap s) := by
  have htiers : P.sumHead.tiers = P.tiers.map Tier.sumHead := rfl
  let w := fastMax s.width 2
  let h0 := fastMax (fastMax (s.degs.headD 0) (s.tails.headD 0)) 1
  let degs0 := h0 :: s.degs.tail
  let tails0 := match s.tails with | [] => [] | [t0] => [t0, t0] | t0 :: t1 :: tr => t0 :: fastMax t0 t1 :: tr
  have hdegs_le : listNatLe s.degs degs0 := by
    dsimp only [degs0, h0]
    cases hd : s.degs with
    | nil => trivial
    | cons d0 dr =>
      simp only [List.headD_cons, List.tail_cons]
      exact ⟨le_trans (le_fastMax_left _ _) (le_fastMax_left _ _), listNatLe_refl _⟩
  have htails_le : listNatLe s.tails tails0 := by
    dsimp only [tails0]
    cases s.tails with
    | nil => trivial
    | cons t0 tr => cases tr with
      | nil => exact ⟨le_refl _, trivial⟩
      | cons t1 tr' => exact ⟨le_refl _, le_fastMax_right _ _, listNatLe_refl _⟩
  have h1 : natDegLe (1 : Power) h0 := by
    have h1d : (1 : Power).deg = 1 := by decide
    have h1s : natDegLe (1 : Power) 1 := by unfold natDegLe; simp [h1d]
    exact natDegLe_mono h1s (le_fastMax_right _ _)
  have hbump : ∀ a, VecNatMonoLe a s.width s.degs s.tails →
      ∀ b ∈ Tier.bump a, VecNatMonoLe b w (vnSumHeadCap s).degs (vnSumHeadCap s).tails := by
    intro a ha b hb
    have hraw : VecNatMonoLe b w degs0 tails0 := by
      rcases a with _ | ⟨p, _ | ⟨q, r⟩⟩
      · simp [Tier.bump] at hb; subst hb
        exact ⟨le_fastMax_right _ _, h1, natDegLe_zero _⟩
      · simp [Tier.bump] at hb
        rcases hb with rfl | rfl
        · refine ⟨le_fastMax_right _ _, ?_, natDegLe_zero _⟩
          have hp0 : natDegLe p h0 :=
            natDegLe_mono ha.2 (le_trans (le_fastMax_right _ _) (le_fastMax_left _ _))
          have hm := natDegLe_max hp0 h1
          have hid : fastMax h0 h0 = h0 := by simp [fastMax_eq_max]
          rwa [hid] at hm
        · refine ⟨le_fastMax_right _ _, h1, ?_⟩
          show natDegLe p (tails0.tail.headD 0)
          dsimp only [tails0]
          cases ht : s.tails with
          | nil => rw [ht] at ha; exact ha.2
          | cons t0 tr =>
            cases tr with
            | nil => rw [ht] at ha; exact ha.2
            | cons t1 tr' =>
              rw [ht] at ha
              exact natDegLe_mono ha.2 (le_fastMax_left _ _)
      · simp [Tier.bump] at hb; subst hb
        refine ⟨le_trans ha.1 (le_fastMax_left _ _), ?_, ha.2.2.mono (listNatLe_tail hdegs_le) (listNatLe_tail htails_le)⟩
        have hm := natDegLe_max (natDegLe_mono ha.2.1 (listNatLe_headD hdegs_le)) h1
        have hid : fastMax h0 h0 = h0 := by simp [fastMax_eq_max]
        change natDegLe (Max.max p 1) (fastMax h0 h0) at hm
        rwa [hid] at hm
    exact hraw.closeTails
  refine ⟨by rw [htiers, List.length_map]; exact hP.1, fun t ht => ?_⟩
  rw [htiers] at ht
  rcases List.mem_map.mp ht with ⟨x, hx, rfl⟩
  let ⟨hxb, _, hxl, hxm⟩ := hP.2 x hx
  have hfm := factor_bits_mul_le x.factor (Factor.above (x.monos.length + 1) (x.top Tier.whole + 1))
  have hfa := factor_bits_above_le (x.monos.length + 1) (x.top Tier.whole + 1)
  have hsz : (x.monos.length + 1).size ≤ fastSizeWide (Nat.add s.count 1) :=
    le_trans (Nat.size_le_size (Nat.succ_le_succ hxl)) (size_le_fastSizeWide _)
  have htw : x.top Tier.whole ≤ s.headDeg := by
    unfold Tier.top
    have aux : ∀ A : List Monomial, (∀ a ∈ A, VecNatMonoShape a s.degs s.tails) →
        (A.map Tier.whole).foldr Max.max 0 ≤ s.headDeg := by
      intro A hA; induction A with
      | nil => simp
      | cons a r ih =>
        simp only [List.map_cons, List.foldr_cons]
        have ha : Tier.whole a ≤ s.headDeg := by
          cases a with
          | nil => simp [Tier.whole]
          | cons p pr =>
            cases pr with
            | nil =>
              exact le_trans (natDegLe_deg_le (hA _ (List.mem_cons_self ..))) (le_fastMax_right _ _)
            | cons _ _ => simp [Tier.whole]
        exact max_le ha (ih fun b hb => hA b (List.mem_cons_of_mem a hb))
    exact aux x.monos (fun a ha => (hxm a ha).2)
  have hpr : ∀ b ∈ prune (([] :: x.monos).flatMap Tier.bump),
      VecNatMonoLe b w (vnSumHeadCap s).degs (vnSumHeadCap s).tails :=
    vecNat_prune_le (fun b hb => by
      rcases List.mem_flatMap.mp hb with ⟨a, ha, hba⟩
      rcases List.mem_cons.mp ha with rfl | hax
      · exact hbump [] ⟨Nat.zero_le _, trivial⟩ b hba
      · exact hbump a (hxm a hax) b hba) (vnCloseTails_tailClosed _ _ _)
  exact ⟨by simp only [Tier.sumHead, vnSumHeadCap, Nat.add_eq] at *; omega, factor_mul_lead_lt _ _, length_prune_le_256 _, hpr⟩

/-! ### `Pol.power`, `Pol.pow`, `Pol.lg` (Exact `Nat` Degree Scaling!) -/

private theorem vecNat_parts_le : ∀ {a : Monomial} {w : ℕ} {degs tails : List ℕ},
    VecNatMonoLe a w degs tails →
    ∀ m ∈ Tier.parts a, VecNatMonoLe m w (degs.map (min · 1)) (tails.map (min · 1))
  | [], _, _, _, _, _, hm => by simp [Tier.parts] at hm
  | [p], w, degs, tails, ha, m, hm => by
    unfold Tier.parts at hm
    split at hm
    · cases hm
    · rename_i hpos
      simp only [List.mem_singleton] at hm; subst hm
      refine ⟨ha.1, ?_⟩
      show natDegLe Power.digits ((tails.map (min · 1)).headD 0)
      have hhd : (tails.map (min · 1)).headD 0 = min (tails.headD 0) 1 := by
        cases tails <;> simp
      rw [hhd]; exact natDegLe_clamp1 ha.2 hpos
  | p :: q :: r, w, degs, tails, ha, m, hm => by
    unfold Tier.parts at hm
    rcases List.mem_append.mp hm with h1 | h2
    · split at h1
      · cases h1
      · rename_i hpos
        simp only [List.mem_singleton] at h1; subst h1
        refine ⟨by have := ha.1; simp at this ⊢; omega, ?_, natDegLe_zero _⟩
        have hhd : (degs.map (min · 1)).headD 0 = min (degs.headD 0) 1 := by
          cases degs <;> simp
        rw [hhd]; exact natDegLe_clamp1 ha.2.1 hpos
    · rcases List.mem_map.mp h2 with ⟨u, hu, rfl⟩
      have htail : VecNatMonoLe (q :: r) (w - 1) degs.tail tails.tail :=
        ⟨by have := ha.1; simp at this ⊢; omega, ha.2.2⟩
      have ih := vecNat_parts_le htail u hu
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
      refine ⟨by have := ha.1; have := ih.1; simp at this ⊢; omega, natDegLe_zero _, ?_⟩
      have hdt : (degs.map (min · 1)).tail = degs.tail.map (min · 1) := by cases degs <;> rfl
      have htt : (tails.map (min · 1)).tail = tails.tail.map (min · 1) := by cases tails <;> rfl
      rw [hdt, htt]; exact ih.2

private theorem vecNat_powers_le (e : Power) {D : ℕ} (he : e.deg ≤ D)
    {a : Monomial} {w : ℕ} {degs tails : List ℕ}
    (ha : VecNatMonoLe a w degs tails) :
    ∀ m ∈ Tier.powers e a, VecNatMonoLe m w (degs.map (Nat.mul D)) (tails.map (Nat.mul D)) := by
  intro m hm
  unfold Tier.powers at hm
  split at hm
  · rcases List.mem_map.mp hm with ⟨u, hu, rfl⟩
    have hpu := vecNat_parts_le ha u hu
    have hlog : e.log ≤ D := by unfold Power.deg at he; omega
    have hmap : ∀ {x : Monomial} {ds ts : List ℕ},
        VecNatMonoShape x (ds.map (min · 1)) (ts.map (min · 1)) →
        VecNatMonoShape (x.map (·.times e.log)) (ds.map (Nat.mul D)) (ts.map (Nat.mul D)) := by
      intro x; induction x with
      | nil => intro _ _ _; trivial
      | cons p r ihx =>
        intro ds ts hx
        have hstep : ∀ (d : ℕ), natDegLe p (min d 1) → natDegLe (p.times e.log) (Nat.mul D d) := by
          intro d hd
          have hmul := natDegLe_mul (k := e.log) hd
          have hle : Nat.mul e.log (min d 1) ≤ Nat.mul D d := by
            simp only [Nat.mul_eq]
            exact Nat.mul_le_mul hlog (Nat.min_le_left d 1)
          exact natDegLe_mono hmul hle
        cases r with
        | nil =>
          simp only [List.map_cons, List.map_nil, VecNatMonoShape] at hx ⊢
          have h1 : (ts.map (min · 1)).headD 0 = min (ts.headD 0) 1 := by cases ts <;> simp
          have h2 : (ts.map (Nat.mul D)).headD 0 = Nat.mul D (ts.headD 0) := by cases ts <;> simp
          rw [h1] at hx; rw [h2]; exact hstep _ hx
        | cons q qr =>
          simp only [List.map_cons, VecNatMonoShape] at hx ⊢
          have h1 : (ds.map (min · 1)).headD 0 = min (ds.headD 0) 1 := by cases ds <;> simp
          have h2 : (ds.map (Nat.mul D)).headD 0 = Nat.mul D (ds.headD 0) := by cases ds <;> simp
          have hdt1 : (ds.map (min · 1)).tail = ds.tail.map (min · 1) := by cases ds <;> rfl
          have htt1 : (ts.map (min · 1)).tail = ts.tail.map (min · 1) := by cases ts <;> rfl
          have hdt2 : (ds.map (Nat.mul D)).tail = ds.tail.map (Nat.mul D) := by cases ds <;> rfl
          have htt2 : (ts.map (Nat.mul D)).tail = ts.tail.map (Nat.mul D) := by cases ts <;> rfl
          rw [h1, hdt1, htt1] at hx; rw [h2, hdt2, htt2]
          exact ⟨hstep _ hx.1, ihx hx.2⟩
    exact ⟨by rw [List.length_map]; exact hpu.1, hmap hpu.2⟩
  · simp only [List.mem_singleton] at hm; subst hm
    have hmap : ∀ {x : Monomial} {ds ts : List ℕ},
        VecNatMonoShape x ds ts →
        VecNatMonoShape (x.map (fun z => if z.deg = 0 then 0 else z.times e.lin + ⟨0, e.log⟩))
          (ds.map (Nat.mul D)) (ts.map (Nat.mul D)) := by
      intro x; induction x with
      | nil => intro _ _ _; trivial
      | cons p r ihx =>
        intro ds ts hx
        cases r with
        | nil =>
          simp only [List.map_cons, List.map_nil, VecNatMonoShape]
          have h2 : (ts.map (Nat.mul D)).headD 0 = Nat.mul D (ts.headD 0) := by cases ts <;> simp
          rw [h2]; exact natDegLe_scale hx he
        | cons q qr =>
          simp only [List.map_cons, VecNatMonoShape]
          have h2 : (ds.map (Nat.mul D)).headD 0 = Nat.mul D (ds.headD 0) := by cases ds <;> simp
          have hdt2 : (ds.map (Nat.mul D)).tail = ds.tail.map (Nat.mul D) := by cases ds <;> rfl
          have htt2 : (ts.map (Nat.mul D)).tail = ts.tail.map (Nat.mul D) := by cases ts <;> rfl
          rw [h2, hdt2, htt2]
          exact ⟨natDegLe_scale hx.1 he, ihx hx.2⟩
    exact ⟨by rw [List.length_map]; exact ha.1, hmap ha.2⟩

def vnPowerBits (s : VecNatSummary) (D : ℕ) : ℕ :=
  let b1 := Nat.add (Nat.add s.bits (fastSizeWide s.tiers)) 2
  let w1 := fastMax s.width 1
  sumBits (Nat.add (Nat.add (Nat.add (Nat.mul D (Nat.add b1 6)) 2)
    (Nat.add (Nat.mul D (Nat.add (fastSizeWide (Nat.add b1 (fastMax (Nat.mul w1 s.maxCoordDeg) 1))) 6)) 2)) 2)
    s.tiers

private theorem tPowerCap_bits_le_vnPowerBits (s : VecNatSummary) (D : ℕ) :
    (tPowerCap s.toPolSummary ⟨D, D⟩).bits ≤ vnPowerBits s D := by
  dsimp only [tPowerCap, tPowerBits, vnPowerBits, sumBits, VecNatSummary.toPolSummary]
  have h1 : s.tiers.size ≤ fastSizeWide s.tiers := size_le_fastSizeWide s.tiers
  have h2 : (s.bits + s.tiers.size + 2 + Max.max (Max.max s.width 1 * s.maxCoordDeg) 1).size ≤
      fastSizeWide (Nat.add (Nat.add (Nat.add s.bits (fastSizeWide s.tiers)) 2)
        (fastMax (Nat.mul (fastMax s.width 1) s.maxCoordDeg) 1)) := by
    refine le_trans (Nat.size_le_size ?_) (size_le_fastSizeWide _)
    simp only [fastMax_eq_max, Nat.add_eq, Nat.mul_eq]; omega
  simp only [fastMax_eq_max, Nat.add_eq, Nat.mul_eq] at h2 ⊢
  have h3 : D * (s.bits + s.tiers.size + 2 + 6) ≤ D * (s.bits + fastSizeWide s.tiers + 2 + 6) :=
    Nat.mul_le_mul_left D (by omega)
  have h4 : D * ((s.bits + s.tiers.size + 2 + Max.max (Max.max s.width 1 * s.maxCoordDeg) 1).size + 6) ≤
      D * (fastSizeWide (s.bits + fastSizeWide s.tiers + 2 + Max.max (Max.max s.width 1 * s.maxCoordDeg) 1) + 6) :=
    Nat.mul_le_mul_left D (by omega)
  omega

def vnPowerCap (s : VecNatSummary) (D : ℕ) : VecNatSummary :=
  let bOut := vnPowerBits s D
  let dt := vnCloseTails s.width (s.degs.map (Nat.mul D)) (s.tails.map (Nat.mul D))
  ⟨bOut, s.width, dt.1, dt.2, fastMax (fastMax s.count (Nat.mul 2 s.width)) 256, fastMax s.tiers 3⟩

theorem VecNatPolLe.of_power {P : Pol} {s : VecNatSummary} {e : Power} {D : ℕ}
    (hP : VecNatPolLe P s) (hd : e.deg ≤ D) :
    VecNatPolLe (P.power e) (vnPowerCap s D) := by
  have hTight := hP.toTightPolLe.of_power_le hd
  let dt := vnCloseTails s.width (s.degs.map (Nat.mul D)) (s.tails.map (Nat.mul D))
  have htc : VecNatTailClosed s.width 0 dt.1 dt.2 := vnCloseTails_tailClosed _ _ _
  have hAlone : ∀ x ∈ P.alone, ∀ a ∈ x.monos, VecNatMonoLe a s.width s.degs s.tails := by
    intro x hx a ha
    unfold Pol.alone at hx
    rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
    have hprod : products u.monos [] = u.monos := by unfold products; cases u.monos <;> simp
    simp only [Tier.mul, hprod] at ha
    exact (hP.2 u hu).2.2.2 a ha
  have hLeadShape : ∀ t ∈ (P.power e).tiers,
      t.factor.lead < 2 ^ 16 ∧ ∀ a ∈ t.monos, VecNatMonoLe a s.width dt.1 dt.2 := by
    unfold Pol.power
    split
    · have hmap : ∀ x ∈ P.alone.map (·.pow e.lin), ∀ a ∈ x.monos, VecNatMonoLe a s.width dt.1 dt.2 := by
        intro x hx a ha
        rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
        simp only [Tier.pow] at ha
        split at ha
        · cases ha
        · rcases List.mem_map.mp ha with ⟨m, hm, rfl⟩
          have hmu := hAlone u hu m hm
          have hlin : e.lin ≤ D := by unfold Power.deg at hd; omega
          have hms : ∀ {y : Monomial} {ds ts : List ℕ},
              VecNatMonoShape y ds ts →
              VecNatMonoShape (y.map (·.times e.lin)) (ds.map (Nat.mul D)) (ts.map (Nat.mul D)) := by
            intro y; induction y with
            | nil => intro _ _ _; trivial
            | cons p pr ihy =>
              intro ds ts hy
              have hstep : ∀ (d : ℕ), natDegLe p d → natDegLe (p.times e.lin) (Nat.mul D d) := fun d hp =>
                natDegLe_mono (natDegLe_mul hp) (Nat.mul_le_mul_right d hlin)
              cases pr with
              | nil =>
                simp only [List.map_cons, List.map_nil, VecNatMonoShape]
                have h2 : (ts.map (Nat.mul D)).headD 0 = Nat.mul D (ts.headD 0) := by cases ts <;> simp
                rw [h2]; exact hstep _ hy
              | cons q qr =>
                simp only [List.map_cons, VecNatMonoShape]
                have h2 : (ds.map (Nat.mul D)).headD 0 = Nat.mul D (ds.headD 0) := by cases ds <;> simp
                have hdt2 : (ds.map (Nat.mul D)).tail = ds.tail.map (Nat.mul D) := by cases ds <;> rfl
                have htt2 : (ts.map (Nat.mul D)).tail = ts.tail.map (Nat.mul D) := by cases ts <;> rfl
                rw [h2, hdt2, htt2]; exact ⟨hstep _ hy.1, ihy hy.2⟩
          exact VecNatMonoLe.closeTails ⟨by rw [List.length_map]; exact hmu.1, hms hmu.2⟩
      unfold Pol.pow
      split
      · rename_i hlin1
        have hD1 : 1 ≤ D := by unfold Power.deg at hd; omega
        have hle_sc : ∀ l : List ℕ, listNatLe l (l.map (Nat.mul D)) := by
          intro l; induction l with
          | nil => trivial
          | cons x r ih =>
            refine ⟨?_, ih⟩
            simp only [Nat.mul_eq]; exact Nat.le_mul_of_pos_left x (by omega)
        intro t ht
        exact ⟨(hP.2 t ht).2.1, fun a ha =>
          ((hP.2 t ht).2.2.2 a ha).mono (le_refl _) (hle_sc _) (hle_sc _) |>.closeTails⟩
      · intro t ht
        let xs := P.alone.map (·.pow e.lin)
        let maxB := xs.foldr (fun x acc => Max.max x.factor.bits acc) 0
        let maxM := xs.foldr (fun x acc => Max.max x.monos.length acc) 0
        have hl : VecNatListLe xs maxB s.width dt.1 dt.2 maxM xs.length := by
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
            rcases List.mem_map.mp hx with ⟨u, _, rfl⟩; exact factor_pow_lead_lt _ _
          exact ⟨hb, hld, hml, hmap x hx⟩
        have hs := (VecNatPolLe.of_sum htc hl).2 t ht
        exact ⟨hs.2.1, hs.2.2.2⟩
    · have hmap : ∀ x ∈ P.alone.map (·.power e), ∀ a ∈ x.monos, VecNatMonoLe a s.width dt.1 dt.2 := by
        intro x hx a ha
        rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
        refine vecNat_maximal_le (fun m hm => ?_) a ha
        rcases List.mem_flatMap.mp hm with ⟨z, hz, hmz⟩
        exact (vecNat_powers_le e hd (hAlone u hu z hz) m hmz).closeTails
      intro t ht
      let xs := P.alone.map (·.power e)
      let maxB := xs.foldr (fun x acc => Max.max x.factor.bits acc) 0
      let maxM := xs.foldr (fun x acc => Max.max x.monos.length acc) 0
      have hl : VecNatListLe xs maxB s.width dt.1 dt.2 maxM xs.length := by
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
        exact ⟨hb, hld, hml, hmap x hx⟩
      have hs := (VecNatPolLe.of_sum htc hl).2 t ht
      exact ⟨hs.2.1, hs.2.2.2⟩
  refine ⟨by dsimp only [vnPowerCap]; rw [fastMax_eq_max]; exact hTight.1, fun t ht => ?_⟩
  let ⟨hb, hl, _⟩ := hTight.2 t ht
  let ⟨hld, hsh⟩ := hLeadShape t ht
  exact ⟨le_trans hb (tPowerCap_bits_le_vnPowerBits s D), hld,
    by dsimp only [vnPowerCap]; simp only [fastMax_eq_max, Nat.mul_eq]; exact hl, hsh⟩

theorem VecNatPolLe.of_pow {P : Pol} {s : VecNatSummary} {k K : ℕ}
    (hP : VecNatPolLe P s) (hk : k ≤ K) :
    VecNatPolLe (P.pow k) (vnPowerCap s K) := by
  have heq : P.pow k = P.power ⟨k, 0⟩ := by unfold Pol.power; simp
  rw [heq]
  exact hP.of_power (by show k + 0 ≤ K; omega)

def vnLgBits (s : VecNatSummary) : ℕ :=
  let b1 := Nat.add (Nat.add s.bits (fastSizeWide s.tiers)) 2
  let w1 := fastMax s.width 1
  sumBits (Nat.add (Nat.add 2
    (Nat.add (Nat.add (fastSizeWide (Nat.add b1 (fastMax (Nat.mul w1 s.maxCoordDeg) 1))) 6) 2)) 2)
    s.tiers

private theorem tLgCap_bits_le_vnLgBits (s : VecNatSummary) :
    (tLgCap s.toPolSummary).bits ≤ vnLgBits s := by
  dsimp only [tLgCap, tPowerCap, tPowerBits, Power.digits, vnLgBits, sumBits, VecNatSummary.toPolSummary]
  have h1 : s.tiers.size ≤ fastSizeWide s.tiers := size_le_fastSizeWide s.tiers
  have h2 : (s.bits + s.tiers.size + 2 + Max.max (Max.max s.width 1 * s.maxCoordDeg) 1).size ≤
      fastSizeWide (Nat.add (Nat.add (Nat.add s.bits (fastSizeWide s.tiers)) 2)
        (fastMax (Nat.mul (fastMax s.width 1) s.maxCoordDeg) 1)) := by
    refine le_trans (Nat.size_le_size ?_) (size_le_fastSizeWide _)
    simp only [fastMax_eq_max, Nat.add_eq, Nat.mul_eq]; omega
  simp only [fastMax_eq_max, Nat.add_eq, Nat.mul_eq] at h2 ⊢
  omega

def vnLgCap (s : VecNatSummary) : VecNatSummary :=
  let bOut := vnLgBits s
  let dt := vnCloseTails s.width (s.degs.map (min · 1)) (s.tails.map (min · 1))
  ⟨bOut, s.width, dt.1, dt.2, fastMax (fastMax s.count (Nat.mul 2 s.width)) 256, fastMax s.tiers 3⟩

theorem VecNatPolLe.of_lg {P : Pol} {s : VecNatSummary} (hP : VecNatPolLe P s) :
    VecNatPolLe P.lg (vnLgCap s) := by
  have hTight := hP.toTightPolLe.of_lg
  let dt := vnCloseTails s.width (s.degs.map (min · 1)) (s.tails.map (min · 1))
  have htc : VecNatTailClosed s.width 0 dt.1 dt.2 := vnCloseTails_tailClosed _ _ _
  have hAlone : ∀ x ∈ P.alone, ∀ a ∈ x.monos, VecNatMonoLe a s.width s.degs s.tails := by
    intro x hx a ha
    unfold Pol.alone at hx
    rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
    have hprod : products u.monos [] = u.monos := by unfold products; cases u.monos <;> simp
    simp only [Tier.mul, hprod] at ha
    exact (hP.2 u hu).2.2.2 a ha
  have hmap : ∀ x ∈ P.alone.map (·.power Power.digits), ∀ a ∈ x.monos, VecNatMonoLe a s.width dt.1 dt.2 := by
    intro x hx a ha
    rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
    refine vecNat_maximal_le (fun m hm => ?_) a ha
    rcases List.mem_flatMap.mp hm with ⟨z, hz, hmz⟩
    rw [powers_log0 Power.digits z rfl] at hmz
    rcases List.mem_map.mp hmz with ⟨v, hv, rfl⟩
    have hpv := vecNat_parts_le (hAlone u hu z hz) v hv
    have hid : v.map (fun y => y.times Power.digits.log) = v := by
      refine List.map_id'' (fun y => ?_) v
      cases y; unfold Power.digits Power.times; change Power.mk (_ * 1) (_ * 1) = Power.mk _ _; simp
    rw [hid]; exact hpv.closeTails
  have hLeadShape : ∀ t ∈ P.lg.tiers,
      t.factor.lead < 2 ^ 16 ∧ ∀ a ∈ t.monos, VecNatMonoLe a s.width dt.1 dt.2 := by
    intro t ht
    change t ∈ (Pol.sum (P.alone.map (·.power Power.digits))).tiers at ht
    let xs := P.alone.map (·.power Power.digits)
    let maxB := xs.foldr (fun x acc => Max.max x.factor.bits acc) 0
    let maxM := xs.foldr (fun x acc => Max.max x.monos.length acc) 0
    have hl : VecNatListLe xs maxB s.width dt.1 dt.2 maxM xs.length := by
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
      exact ⟨hb, hld, hml, hmap x hx⟩
    have hs := (VecNatPolLe.of_sum htc hl).2 t ht
    exact ⟨hs.2.1, hs.2.2.2⟩
  refine ⟨by dsimp only [vnLgCap]; rw [fastMax_eq_max]; exact hTight.1, fun t ht => ?_⟩
  let ⟨hb, hl, _⟩ := hTight.2 t ht
  let ⟨hld, hsh⟩ := hLeadShape t ht
  exact ⟨le_trans hb (tLgCap_bits_le_vnLgBits s), hld,
    by dsimp only [vnLgCap]; simp only [fastMax_eq_max, Nat.mul_eq]; exact hl, hsh⟩

/-! ### `Pol.one`, `Pol.self` -/

theorem VecNatPolLe.of_one {c : Factor} {A : List Monomial} {b w m : ℕ}
    {degs tails : List ℕ}
    (hlead : c.lead < 2 ^ 16) (hb : c.bits ≤ b) (hm : A.length ≤ m)
    (hA : ∀ a ∈ A, VecNatMonoLe a w degs tails) :
    VecNatPolLe (Pol.one c A) ⟨b, w, degs, tails, m, 1⟩ := by
  refine ⟨by simp [Pol.tiers, Pol.one], fun t ht => ?_⟩
  simp only [Pol.tiers, Pol.one, List.mem_singleton] at ht; subst ht
  exact ⟨hb, hlead, hm, hA⟩

theorem VecNatPolLe.of_one_1_nil : VecNatPolLe (Pol.one 1 []) ⟨0, 0, [], [], 0, 1⟩ :=
  VecNatPolLe.of_one factor_one_lead_lt (by decide) (by simp) (fun _ h => by cases h)

theorem VecNatPolLe.of_one_const {c : Factor} {b : ℕ}
    (hlead : c.lead < 2 ^ 16) (hb : c.bits ≤ b) :
    VecNatPolLe (Pol.one c []) ⟨b, 0, [], [], 0, 1⟩ :=
  VecNatPolLe.of_one hlead hb (by simp) (fun _ h => by cases h)

theorem VecNatPolLe.of_one_above {n e N E : ℕ} (hn : n ≤ N) (he : e ≤ E) :
    VecNatPolLe (Pol.one (Factor.above n e) []) ⟨N.size + E + 4, 0, [], [], 0, 1⟩ :=
  VecNatPolLe.of_one_const (factor_above_lead_lt n e)
    (le_trans (factor_bits_above_le n e) (by have := Nat.size_le_size hn; omega))

theorem VecNatPolLe.of_one_mk0 {e E : ℕ} (he : e ≤ E) :
    VecNatPolLe (Pol.one (Factor.mk 0 e) []) ⟨E, 0, [], [], 0, 1⟩ :=
  VecNatPolLe.of_one_const (by show 0 < 2 ^ 16; omega) (by simpa [Factor.bits] using he)

theorem VecNatPolLe.of_one_vec_general {c : Factor} {A : List Monomial} {b w m : ℕ}
    {degs tails : List ℕ}
    (hlead : c.lead < 2 ^ 16) (hbits : c.bits ≤ b) (hlen : A.length ≤ m)
    (hA : (A.all fun a => Nat.ble a.length w && checkVecNatMonoShape a degs tails) = true) :
    VecNatPolLe (Pol.one c A) ⟨b, w, degs, tails, m, 1⟩ := by
  refine VecNatPolLe.of_one hlead hbits hlen fun a ha => ?_
  have h1 := List.all_eq_true.mp hA a ha
  simp only [Bool.and_eq_true] at h1
  exact ⟨Nat.ble_eq.mp h1.1, vecNatMonoShape_of_check h1.2⟩

def vnSelf1Summary (k : ℕ) : VecNatSummary :=
  ⟨0, k + 2, List.replicate k 0 ++ [1], [], 1, 1⟩

def vnSelf2Summary (k : ℕ) : VecNatSummary :=
  ⟨0, k + 1, [], List.replicate k 0 ++ [1], 1, 1⟩

private theorem vecNatMonoShape_self1 : ∀ k : ℕ,
    VecNatMonoShape (List.replicate k (0 : Power) ++ [1, 0]) (List.replicate k 0 ++ [1]) []
  | 0 => ⟨by show natDegLe 1 1; unfold natDegLe; rw [ite_eq_right (by omega)]; decide,
          natDegLe_zero 0⟩
  | k + 1 => by
    have hne : List.replicate k (0 : Power) ++ [1, 0] ≠ [] := by simp
    rcases List.exists_cons_of_ne_nil hne with ⟨h, t, hEq⟩
    have ih := vecNatMonoShape_self1 k
    rw [List.replicate_succ, List.cons_append, hEq]
    rw [hEq] at ih
    exact ⟨natDegLe_zero 0, ih⟩

private theorem vecNatMonoShape_self2 : ∀ k : ℕ,
    VecNatMonoShape (List.replicate k (0 : Power) ++ [1]) [] (List.replicate k 0 ++ [1])
  | 0 => by show natDegLe 1 1; unfold natDegLe; rw [ite_eq_right (by omega)]; decide
  | k + 1 => by
    have hne : List.replicate k (0 : Power) ++ [1] ≠ [] := by simp
    rcases List.exists_cons_of_ne_nil hne with ⟨h, t, hEq⟩
    have ih := vecNatMonoShape_self2 k
    rw [List.replicate_succ, List.cons_append, hEq]
    rw [hEq] at ih
    exact ⟨natDegLe_zero 0, ih⟩

theorem VecNatPolLe.of_self_fst (k : ℕ) : VecNatPolLe (Pol.self k).1 (vnSelf1Summary k) := by
  refine VecNatPolLe.of_one factor_one_lead_lt (by decide) (by simp) fun a ha => ?_
  simp only [List.mem_singleton] at ha; subst ha
  exact ⟨by simp, vecNatMonoShape_self1 k⟩

theorem VecNatPolLe.of_self_snd (k : ℕ) : VecNatPolLe (Pol.self k).2 (vnSelf2Summary k) := by
  refine VecNatPolLe.of_one factor_one_lead_lt (by decide) (by simp) fun a ha => ?_
  simp only [List.mem_singleton] at ha; subst ha
  exact ⟨by simp, vecNatMonoShape_self2 k⟩

theorem VecNatPolLe.of_self (k : ℕ) :
    VecNatPolLe (Pol.self k).1 (vnSelf1Summary k) ∧ VecNatPolLe (Pol.self k).2 (vnSelf2Summary k) :=
  ⟨VecNatPolLe.of_self_fst k, VecNatPolLe.of_self_snd k⟩

/-! ## 7. Per-Variable Substitution (`VecNatSubstLe` & `VecNatPolLe.of_subst`) -/

/-- Per-coordinate substitution invariant: `es` is a `List (VecNatSummary × VecNatSummary)`
bounding `((σ 0).1, (σ 0).2)`, `((σ 1).1, (σ 1).2)`, ... -/
def VecNatSubstLe (σ : ℕ → Pol × Pol) : List (VecNatSummary × VecNatSummary) → Prop
  | [] => True
  | (s1, s2) :: rest =>
      (VecNatPolLe (σ 0).1 s1 ∧ VecNatPolLe (σ 0).2 s2) ∧
      VecNatSubstLe (fun j => σ (j + 1)) rest

def vnOneUnit : VecNatSummary := ⟨0, 0, [], [], 0, 1⟩

def vnMulCapKeepTiers (s t : VecNatSummary) : VecNatSummary :=
  let w := fastMax s.width t.width
  let dt := vnMulVecs w s.degs s.tails t.degs t.tails
  ⟨sumBits (Nat.add (Nat.add s.bits t.bits) 2) (Nat.mul s.tiers t.tiers),
   w, dt.1, dt.2, fastMax (fastMax s.count t.count) 256, fastMax t.tiers 3⟩

theorem VecNatPolLe.of_mul_keepTiers {P Q : Pol} {s t : VecNatSummary}
    (hP : VecNatPolLe P s) (hQ : VecNatPolLe Q t) :
    VecNatPolLe (P.mul Q) (vnMulCapKeepTiers s t) :=
  (hP.of_mul hQ).mono_le ⟨le_refl _, le_refl _, listNatLe_refl _, listNatLe_refl _, le_refl _,
    le_fastMax_right _ _⟩

theorem VecNatPolLe.of_right_mul_keepTiers {Q : Pol} {s t : VecNatSummary}
    (hQ : VecNatPolLe Q t) :
    VecNatPolLe Q (vnMulCapKeepTiers s t) := by
  have hbits : t.bits ≤ (vnMulCapKeepTiers s t).bits := by
    dsimp only [vnMulCapKeepTiers, sumBits]
    simp only [Nat.add_eq]; omega
  refine ⟨le_trans hQ.1 (le_fastMax_left _ _), fun x hx => ?_⟩
  let ⟨hxb, hld, hxl, hxm⟩ := hQ.2 x hx
  refine ⟨le_trans hxb hbits, hld,
    le_trans hxl (le_trans (le_fastMax_right _ _) (le_fastMax_left _ _)), fun a ha => ?_⟩
  have h0 : VecNatMonoLe [] s.width s.degs s.tails := ⟨Nat.zero_le _, trivial⟩
  exact vecNatMonoLe_join_add h0 (hxm a ha)

def vnSubstMonStep (d t : ℕ) (s1 s2 rCap : VecNatSummary) : VecNatSummary :=
  match (if d == 0 then rCap else vnMulCapKeepTiers (vnPowerCap s1 d) rCap) with
  | ⟨wb, ww, wd, wt, wc, wn⟩ =>
    if t == 0 then ⟨wb, ww, wd, wt, wc, wn⟩
    else VecNatSummary.max ⟨wb, ww, wd, wt, wc, wn⟩ (vnPowerCap s2 t)

private theorem vnSubstMonStep_right {Q : Pol} (d t : ℕ) (s1 s2 rCap : VecNatSummary)
    (hQ : VecNatPolLe Q rCap) :
    VecNatPolLe Q (vnSubstMonStep d t s1 s2 rCap) := by
  unfold vnSubstMonStep
  have h1 : VecNatPolLe Q (if d == 0 then rCap else vnMulCapKeepTiers (vnPowerCap s1 d) rCap) := by
    split
    · exact hQ
    · exact hQ.of_right_mul_keepTiers
  by_cases ht : (t == 0) = true
  · simp only [ht, ↓reduceIte]; exact h1
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]; exact h1.mono_le (VecNatSummary.le_max_left _ _)

private theorem vnSubstMonStep_mul {P Q : Pol} {dv : ℕ} (hd : dv ≠ 0) (t : ℕ) {s1 s2 rCap : VecNatSummary}
    (hP : VecNatPolLe P (vnPowerCap s1 dv)) (hQ : VecNatPolLe Q rCap) :
    VecNatPolLe (P.mul Q) (vnSubstMonStep dv t s1 s2 rCap) := by
  unfold vnSubstMonStep
  have hbeq : (dv == 0) = false := beq_false_of_ne hd
  rw [hbeq]; dsimp only [Bool.false_eq_true, ↓reduceIte]
  have h1 := hP.of_mul_keepTiers hQ
  by_cases ht : (t == 0) = true
  · simp only [ht, ↓reduceIte]; exact h1
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]; exact h1.mono_le (VecNatSummary.le_max_left _ _)

private theorem vnSubstMonStep_ge_tail (d : ℕ) {tv : ℕ} (ht : tv ≠ 0) (s1 s2 rCap : VecNatSummary) :
    (vnPowerCap s2 tv).Le (vnSubstMonStep d tv s1 s2 rCap) := by
  unfold vnSubstMonStep
  have hbeq : (tv == 0) = false := beq_false_of_ne ht
  rw [hbeq]; dsimp only [Bool.false_eq_true, ↓reduceIte]
  exact VecNatSummary.le_max_right _ _

/-- Per-monomial substitution cap: walks `degs`, `tails`, `entries` in lockstep,
skipping every `0` coordinate in O(1)! -/
def vnSubstMonGo : List ℕ → List ℕ →
    List (VecNatSummary × VecNatSummary) → VecNatSummary
  | _, _, [] => vnOneUnit
  | [], [], _ => vnOneUnit
  | ds, ts, (s1, s2) :: rest =>
    match vnSubstMonGo ds.tail ts.tail rest with
    | ⟨rb, rw, rd, rt, rc, rn⟩ =>
      vnSubstMonStep (ds.headD 0) (ts.headD 0) s1 s2 ⟨rb, rw, rd, rt, rc, rn⟩

private theorem vnSubstMonGo_one : ∀ (es : List (VecNatSummary × VecNatSummary)) (ds ts : List ℕ),
    VecNatPolLe (Pol.one 1 []) (vnSubstMonGo ds ts es)
  | [], ds, ts => by
    have h : vnSubstMonGo ds ts [] = vnOneUnit := by cases ds <;> cases ts <;> rfl
    rw [h]; exact VecNatPolLe.of_one_1_nil
  | (s1, s2) :: rest, [], [] => VecNatPolLe.of_one_1_nil
  | (s1, s2) :: rest, [], t0 :: tr =>
    vnSubstMonStep_right _ _ _ _ _ (vnSubstMonGo_one rest [] tr)
  | (s1, s2) :: rest, d0 :: dr, ts =>
    vnSubstMonStep_right _ _ _ _ _ (vnSubstMonGo_one rest dr ts.tail)

private theorem vnSubstMonGo_tail {Q : Pol} (ds ts : List ℕ) (s1 s2 : VecNatSummary)
    (rest : List (VecNatSummary × VecNatSummary))
    (hQ : VecNatPolLe Q (vnSubstMonGo ds.tail ts.tail rest)) :
    VecNatPolLe Q (vnSubstMonGo ds ts ((s1, s2) :: rest)) := by
  cases ds with
  | nil =>
    cases ts with
    | nil =>
      have h : vnSubstMonGo [] [] rest = vnOneUnit := by cases rest <;> rfl
      show VecNatPolLe Q vnOneUnit
      rw [← h]; exact hQ
    | cons t0 tr => exact vnSubstMonStep_right _ _ _ _ _ hQ
  | cons d0 dr => exact vnSubstMonStep_right _ _ _ _ _ hQ

theorem VecNatPolLe.of_substMon :
    ∀ {σ : ℕ → Pol × Pol} {entries : List (VecNatSummary × VecNatSummary)}
      {a : Monomial} {ds ts : List ℕ},
      VecNatSubstLe σ entries →
      a.length ≤ entries.length →
      VecNatMonoShape a ds ts →
      VecNatPolLe (Pol.substMon σ 0 a) (vnSubstMonGo ds ts entries) := by
  suffices h : ∀ (entries : List (VecNatSummary × VecNatSummary))
      (σ : ℕ → Pol × Pol) (j : ℕ) (a : Monomial) (ds ts : List ℕ),
      VecNatSubstLe (fun k => σ (j + k)) entries →
      a.length ≤ entries.length →
      VecNatMonoShape a ds ts →
      VecNatPolLe (Pol.substMon σ j a) (vnSubstMonGo ds ts entries) by
    intro σ entries a ds ts hσ hlen ha
    exact h entries σ 0 a ds ts (by simpa using hσ) hlen ha
  intro entries
  induction entries with
  | nil =>
    intro σ j a ds ts _ hlen _
    have ha0 : a = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst ha0
    have hcap : vnSubstMonGo ds ts [] = vnOneUnit := by cases ds <;> cases ts <;> rfl
    rw [hcap]
    exact VecNatPolLe.of_one_1_nil
  | cons hd rest ih =>
    rcases hd with ⟨s1, s2⟩
    intro σ j a ds ts hσ hlen ha
    have h0 : VecNatPolLe (σ j).1 s1 ∧ VecNatPolLe (σ j).2 s2 := by simpa using hσ.1
    have hrest : VecNatSubstLe (fun k => σ (j + 1 + k)) rest := by
      have : (fun k => σ (j + (k + 1))) = (fun k => σ (j + 1 + k)) := by funext k; congr 1; omega
      rw [← this]; exact hσ.2
    have hvOne : VecNatPolLe (Pol.one 1 []) (vnSubstMonGo ds ts ((s1, s2) :: rest)) :=
      vnSubstMonGo_one ((s1, s2) :: rest) ds ts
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
            rw [hts] at ha
            have hp0 : p = 0 := by simpa [VecNatMonoShape, natDegLe] using ha
            subst hp0; exact absurd power_zero_deg_eq hne0
          | cons t0 tr =>
            rw [hts] at ha
            by_cases ht0 : t0 = 0
            · subst ht0
              have hp0 : p = 0 := by simpa [VecNatMonoShape, natDegLe] using ha
              subst hp0; exact absurd power_zero_deg_eq hne0
            · have hpow := h0.2.of_power (natDegLe_deg_le ha)
              have hle : (vnPowerCap s2 t0).Le (vnSubstMonGo ds (t0 :: tr) ((s1, s2) :: rest)) := by
                cases ds <;> exact vnSubstMonStep_ge_tail _ ht0 s1 s2 _
              exact hpow.mono_le hle
      | cons q qr =>
        have hlen' : (q :: qr).length ≤ rest.length := by simp at hlen ⊢; omega
        have hrec := ih σ (j + 1) (q :: qr) ds.tail ts.tail hrest hlen' ha.2
        simp only [Pol.substMon]
        split
        · exact vnSubstMonGo_tail ds ts s1 s2 rest hrec
        · rename_i hne0
          cases hds : ds with
          | nil =>
            rw [hds] at ha
            have hp0 : p = 0 := by simpa [VecNatMonoShape, natDegLe] using ha.1
            subst hp0; exact absurd power_zero_deg_eq hne0
          | cons d0 dr =>
            rw [hds] at ha
            by_cases hd0 : d0 = 0
            · subst hd0
              have hp0 : p = 0 := by simpa [VecNatMonoShape, natDegLe] using ha.1
              subst hp0; exact absurd power_zero_deg_eq hne0
            · have hp := h0.1.of_power (natDegLe_deg_le ha.1)
              exact vnSubstMonStep_mul hd0 (ts.headD 0) hp (by rw [hds] at hrec; exact hrec)

def vnLargestCap (sm : VecNatSummary) (k : ℕ) : VecNatSummary :=
  let n := fastMax sm.tiers 3
  let nn := Nat.add n n
  let step := Nat.add 2 (Nat.add (Nat.mul 15 (Nat.mul nn nn)) (Nat.mul 3 nn))
  let dt := vnCloseTails sm.width sm.degs sm.tails
  ⟨Nat.add sm.bits (Nat.mul k step), sm.width, dt.1, dt.2, fastMax sm.count 256, n⟩

private theorem VecNatPolLe.of_largest {l : List Pol} {s : VecNatSummary} {k : ℕ}
    (hl : ∀ P ∈ l, VecNatPolLe P s) (hk : l.length ≤ k) :
    VecNatPolLe (Pol.largest l) (vnLargestCap s k) := by
  let dt := vnCloseTails s.width s.degs s.tails
  have htc : VecNatTailClosed s.width 0 dt.1 dt.2 := vnCloseTails_tailClosed _ _ _
  have hL : ∀ P ∈ l, VecNatPolLe P ⟨s.bits, s.width, dt.1, dt.2, s.count, s.tiers⟩ :=
    fun P hP => ⟨(hl P hP).1, fun t ht =>
      let ⟨h1, h2, h3, h4⟩ := (hl P hP).2 t ht
      ⟨h1, h2, h3, fun a ha => (h4 a ha).closeTails⟩⟩
  let n := fastMax s.tiers 3
  let nn := Nat.add n n
  let step := Nat.add 2 (Nat.add (Nat.mul 15 (Nat.mul nn nn)) (Nat.mul 3 nn))
  have hstep2 : 2 ≤ step := by dsimp only [step]; simp only [Nat.add_eq]; omega
  unfold Pol.largest
  split
  · have haux : ∀ xs : List Pol, (∀ P ∈ xs, VecNatPolLe P ⟨s.bits, s.width, dt.1, dt.2, s.count, s.tiers⟩) →
        ((xs.map (·.first)).foldr Tier.max ⟨1, []⟩).factor.bits ≤ s.bits + 2 * xs.length ∧
        ((xs.map (·.first)).foldr Tier.max ⟨1, []⟩).factor.lead < 2 ^ 16 ∧
        ((xs.map (·.first)).foldr Tier.max ⟨1, []⟩).monos.length ≤ 256 ∧
        ∀ a ∈ ((xs.map (·.first)).foldr Tier.max ⟨1, []⟩).monos, VecNatMonoLe a s.width dt.1 dt.2 := by
      intro xs; induction xs with
      | nil =>
        intro _; have h10 : (1 : Factor).bits = 0 := by decide
        exact ⟨by simp [h10], factor_one_lead_lt, by simp, fun _ h => by cases h⟩
      | cons P r ih =>
        intro hxs
        have hP := (hxs P (List.mem_cons_self ..)).2 P.first (List.mem_cons_self ..)
        have hPb : P.first.factor.bits ≤ s.bits := hP.1
        have hr := ih fun Q hQ => hxs Q (List.mem_cons_of_mem P hQ)
        have hmb := factor_bits_max_le P.first.factor ((r.map (·.first)).foldr Tier.max ⟨1, []⟩).factor
        exact ⟨by simp only [List.map_cons, List.foldr_cons, List.length_cons, Tier.max]; omega,
          factor_max_lead_lt _ _, length_union_le_256 _ _, vecNat_union_le hP.2.2.2 hr.2.2.2 htc⟩
    have h1 := haux l hL
    have hb : s.bits + 2 * l.length ≤ (vnLargestCap s k).bits := by
      have hmul : 2 * l.length ≤ k * step := by
        calc 2 * l.length = l.length * 2 := Nat.mul_comm ..
          _ ≤ k * step := Nat.mul_le_mul hk hstep2
      dsimp only [vnLargestCap, step, nn, n] at hmul ⊢; simp only [Nat.add_eq, Nat.mul_eq] at hmul ⊢; omega
    refine ⟨by dsimp only [vnLargestCap]; simp [Pol.tiers, fastMax_eq_max], fun t ht => ?_⟩
    simp only [Pol.tiers, List.mem_singleton] at ht; subst ht
    exact ⟨le_trans h1.1 hb, h1.2.1, le_trans h1.2.2.1 (le_fastMax_right _ _), h1.2.2.2⟩
  · have hfold : ∀ xs : List Pol, (∀ P ∈ xs, VecNatPolLe P ⟨s.bits, s.width, dt.1, dt.2, s.count, s.tiers⟩) →
        VecNatListLe (xs.foldr Pol.max (Pol.one 1 [])).tiers
          (s.bits + xs.length * step) s.width dt.1 dt.2 (fastMax s.count 256) n := by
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
        set B := s.bits + r.length * step
        have h1 : ∀ x ∈ P.tiers, x.factor.bits ≤ B ∧ x.factor.lead < 2 ^ 16 ∧
            x.monos.length ≤ fastMax s.count 256 ∧ ∀ a ∈ x.monos, VecNatMonoLe a s.width dt.1 dt.2 := by
          intro x hx; let ⟨a, b, c, d⟩ := hP.2 x hx
          dsimp only at a c
          exact ⟨by omega, b, le_trans c (le_fastMax_left _ _), d⟩
        have hp := vecNat_pair (r.foldr Pol.max (Pol.one 1 [])).tiers P.tiers B s.width dt.1 dt.2
          (fastMax s.count 256) htc h1 hr.2
        have hlen : (Pol.pair P.tiers (r.foldr Pol.max (Pol.one 1 [])).tiers).length ≤ nn := by
          have hP1 : P.tiers.length ≤ n := le_trans hP.1 (le_fastMax_left _ _)
          have hr1 : (r.foldr Pol.max (Pol.one 1 [])).tiers.length ≤ n := hr.1
          dsimp only [nn]; simp only [Nat.add_eq]; omega
        have hl' : VecNatListLe (Pol.pair P.tiers (r.foldr Pol.max (Pol.one 1 [])).tiers)
            (B + 2) s.width dt.1 dt.2 (Max.max (fastMax s.count 256) 256) nn :=
          ⟨hlen, fun x hx => let ⟨a, b, c, d⟩ := hp.2 x hx
            ⟨a, b, by rw [fastMax_eq_max] at c; omega, d⟩⟩
        have hj := vecNat_join [1, 2, 4, 16, 256] (Pol.pair P.tiers (r.foldr Pol.max (Pol.one 1 [])).tiers)
          (B + 2) s.width dt.1 dt.2 (fastMax s.count 256) nn htc hl'
        have hstep_eq : B + 2 + 5 * (3 * (nn * nn)) + 3 * nn = s.bits + (r.length + 1) * step := by
          dsimp only [B, step]; simp only [Nat.add_eq, Nat.mul_eq]; ring
        have hsum_step : VecNatListLe (Pol.sum (Pol.pair P.tiers (r.foldr Pol.max (Pol.one 1 [])).tiers)).tiers
            (s.bits + (r.length + 1) * step) s.width dt.1 dt.2 (fastMax s.count 256) n := by
          have hn3 : 3 ≤ n := le_fastMax_right _ _
          have h10 : (1 : Factor).bits = 0 := by decide
          have hfin : ∀ ys, VecNatListLe ys (s.bits + (r.length + 1) * step) s.width dt.1 dt.2 (Max.max (fastMax s.count 256) 256) 3 →
              VecNatListLe (match ys with | [] => Pol.one 1 [] | t :: rs => ⟨t, rs⟩).tiers
                (s.bits + (r.length + 1) * step) s.width dt.1 dt.2 (fastMax s.count 256) n := by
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
    have hb : s.bits + l.length * step ≤ (vnLargestCap s k).bits := by
      have hmul : l.length * step ≤ k * step := Nat.mul_le_mul_right step hk
      dsimp only [vnLargestCap, step, nn, n] at hmul ⊢; simp only [Nat.add_eq, Nat.mul_eq] at hmul ⊢; omega
    exact ⟨hf.1, fun t ht => let ⟨a, b, c, d⟩ := hf.2 t ht; ⟨le_trans a hb, b, c, d⟩⟩

def vnSubstCap (s : VecNatSummary) (entries : List (VecNatSummary × VecNatSummary)) : VecNatSummary :=
  match vnSubstMonGo s.degs s.tails entries with
  | ⟨mb, mw, md, mt, mc, mn⟩ =>
    match vnLargestCap ⟨mb, mw, md, mt, mc, mn⟩ s.count with
    | ⟨lb, lw, ld, lt, lc, ln⟩ =>
      match vnMulCap ⟨s.bits, 0, [], [], 0, 1⟩ ⟨lb, lw, ld, lt, lc, ln⟩ with
      | ⟨tb, tw, td, tt, tc, tn⟩ =>
        ⟨sumBits tb (Nat.mul s.tiers tn), tw, td, tt, fastMax tc 256, 3⟩

theorem VecNatPolLe.of_subst {P : Pol} {σ : ℕ → Pol × Pol} {s : VecNatSummary}
    {entries : List (VecNatSummary × VecNatSummary)}
    (hP : VecNatPolLe P s) (hσ : VecNatSubstLe σ entries) (hw : s.width ≤ entries.length) :
    VecNatPolLe (P.subst σ) (vnSubstCap s entries) := by
  unfold Pol.subst; dsimp only; rw [Pol.recall_table]
  let sm := vnSubstMonGo s.degs s.tails entries
  let sl := vnLargestCap sm s.count
  let st := vnMulCap ⟨s.bits, 0, [], [], 0, 1⟩ sl
  have htier : ∀ t ∈ P.tiers,
      VecNatPolLe (Pol.mul (Pol.one t.factor []) (Pol.largest (t.monos.map (Pol.substMon σ 0)))) st := by
    intro t ht
    let ⟨htb, hld, htl, htm⟩ := hP.2 t ht
    have h1 : VecNatPolLe (Pol.one t.factor []) ⟨s.bits, 0, [], [], 0, 1⟩ :=
      VecNatPolLe.of_one_const hld htb
    have hml : ∀ Q ∈ t.monos.map (Pol.substMon σ 0), VecNatPolLe Q sm := by
      intro Q hQ
      rcases List.mem_map.mp hQ with ⟨a, ha, rfl⟩
      exact VecNatPolLe.of_substMon hσ (le_trans (htm a ha).1 hw) (htm a ha).2
    have hlen : (t.monos.map (Pol.substMon σ 0)).length ≤ s.count := by rw [List.length_map]; exact htl
    have hlg' : VecNatPolLe (Pol.largest (t.monos.map (Pol.substMon σ 0))) sl :=
      VecNatPolLe.of_largest hml hlen
    exact h1.of_mul hlg'
  have hl : VecNatListLe (P.tiers.flatMap fun t =>
      (Pol.mul (Pol.one t.factor []) (Pol.largest (t.monos.map (Pol.substMon σ 0)))).tiers)
      st.bits st.width st.degs st.tails st.count (Nat.mul s.tiers st.tiers) := by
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
  exact VecNatPolLe.of_sum (vnMulVecs_tailClosed _ _ _ _ _) hl

/-! ## 8. Compositional `VecNatSubstLe` Combinators & `VecNatPolPair2Le` -/

theorem VecNatSubstLe.nil (σ : ℕ → Pol × Pol) : VecNatSubstLe σ [] := trivial

theorem VecNatSubstLe.of_eq {σ τ : ℕ → Pol × Pol} {es : List (VecNatSummary × VecNatSummary)}
    (heq : σ = τ) (h : VecNatSubstLe τ es) : VecNatSubstLe σ es := heq ▸ h

theorem VecNatSubstLe.of_keep {σ : ℕ → Pol × Pol} {es : List (VecNatSummary × VecNatSummary)}
    (h : VecNatSubstLe σ es) : VecNatSubstLe (QL.Named.keep σ) es := h

def vnSelfEntriesFrom : ℕ → ℕ → List (VecNatSummary × VecNatSummary)
  | _, 0 => []
  | k, n + 1 => (vnSelf1Summary k, vnSelf2Summary k) :: vnSelfEntriesFrom (k + 1) n

def vnSelfEntries (w : ℕ) : List (VecNatSummary × VecNatSummary) := vnSelfEntriesFrom 0 w

theorem vnSelfEntriesFrom_length : ∀ k n, (vnSelfEntriesFrom k n).length = n
  | _, 0 => rfl
  | k, n + 1 => by simp [vnSelfEntriesFrom, vnSelfEntriesFrom_length (k + 1) n]

theorem vnSelfEntries_length (w : ℕ) : (vnSelfEntries w).length = w := vnSelfEntriesFrom_length 0 w

private theorem vecNatSubstLe_self_from : ∀ n k, VecNatSubstLe (fun j => Pol.self (k + j)) (vnSelfEntriesFrom k n)
  | 0, _ => trivial
  | n + 1, k => by
    refine ⟨⟨by simpa using VecNatPolLe.of_self_fst k, by simpa using VecNatPolLe.of_self_snd k⟩, ?_⟩
    have heq : (fun j => Pol.self (k + (j + 1))) = (fun j => Pol.self (k + 1 + j)) := by
      funext j; congr 1; omega
    rw [heq]; exact vecNatSubstLe_self_from n (k + 1)

theorem VecNatSubstLe.of_self (w : ℕ) : VecNatSubstLe Pol.self (vnSelfEntries w) := by
  have h := vecNatSubstLe_self_from w 0
  have heq : (fun j => Pol.self (0 + j)) = Pol.self := by funext j; simp
  rw [heq] at h; exact h

theorem VecNatSubstLe.of_const {P Q : Pol} {sP sQ : VecNatSummary} (w : ℕ)
    (hP : VecNatPolLe P sP) (hQ : VecNatPolLe Q sQ) :
    VecNatSubstLe (fun _ => (P, Q)) (List.replicate w (sP, sQ)) := by
  induction w with
  | zero => trivial
  | succ n ih => exact ⟨⟨hP, hQ⟩, ih⟩

theorem VecNatSubstLe.of_cons {P : Pol} {σ : ℕ → Pol × Pol}
    {sP s01 s02 : VecNatSummary} {rest : List (VecNatSummary × VecNatSummary)}
    (hP : VecNatPolLe P sP) (hσ : VecNatSubstLe σ ((s01, s02) :: rest)) :
    VecNatSubstLe (Pol.cons P σ) ((sP, vnAddCap sP s02) :: (s01, s02) :: rest) :=
  ⟨⟨hP, hP.of_add hσ.1.2⟩, hσ⟩

theorem VecNatSubstLe.of_cons_take {P : Pol} {σ : ℕ → Pol × Pol}
    {sP s01 s02 : VecNatSummary} {rest : List (VecNatSummary × VecNatSummary)} {w : ℕ}
    (hP : VecNatPolLe P sP) (hσ : VecNatSubstLe σ ((s01, s02) :: rest)) :
    VecNatSubstLe (Pol.cons P σ) (((sP, vnAddCap sP s02) :: (s01, s02) :: rest).take w) := by
  have hfull := VecNatSubstLe.of_cons hP hσ
  have htake : ∀ (τ : ℕ → Pol × Pol) (es : List (VecNatSummary × VecNatSummary)) (k : ℕ),
      VecNatSubstLe τ es → VecNatSubstLe τ (es.take k) := by
    intro τ es; induction es generalizing τ with
    | nil => intro k _; simp [VecNatSubstLe]
    | cons e r ih =>
      intro k h
      cases k with
      | zero => trivial
      | succ k' => exact ⟨h.1, ih _ k' h.2⟩
  exact htake _ _ w hfull

theorem VecNatSubstLe.of_consWith {P : Pol} {S : Thunk Pol} {σ : ℕ → Pol × Pol}
    {sP sS : VecNatSummary} {rest : List (VecNatSummary × VecNatSummary)}
    (hP : VecNatPolLe P sP) (hS : VecNatPolLe S.get sS) (hσ : VecNatSubstLe σ rest) :
    VecNatSubstLe (Pol.consWith P S σ) ((sP, sS) :: rest) :=
  ⟨⟨hP, hS⟩, hσ⟩

theorem VecNatSubstLe.of_shift {σ : ℕ → Pol × Pol} {es : List (VecNatSummary × VecNatSummary)}
    (h : VecNatSubstLe σ es) :
    VecNatSubstLe (fun j => ((σ j).1.shift, (σ j).2.shift))
      (es.map fun p => (vnShiftCap p.1, vnShiftCap p.2)) := by
  induction es generalizing σ with
  | nil => trivial
  | cons e r ih => exact ⟨⟨h.1.1.of_shift, h.1.2.of_shift⟩, ih h.2⟩

theorem VecNatSubstLe.of_recall (n : ℕ) {σ : ℕ → Pol × Pol} {es : List (VecNatSummary × VecNatSummary)}
    (h : VecNatSubstLe σ es) :
    VecNatSubstLe (Pol.recall (Pol.table n σ) σ) es := by
  rw [Pol.recall_table]; exact h

def vnEntriesMaxWidth : List (VecNatSummary × VecNatSummary) → ℕ
  | [] => 0
  | (s1, s2) :: r => fastMax (fastMax s1.width s2.width) (vnEntriesMaxWidth r)

theorem VecNatSubstLe.of_trans {σ τ : ℕ → Pol × Pol}
    {eσ eτ : List (VecNatSummary × VecNatSummary)}
    (hσ : VecNatSubstLe σ eσ) (hτ : VecNatSubstLe τ eτ) (hw : vnEntriesMaxWidth eσ ≤ eτ.length) :
    VecNatSubstLe (fun j => ((σ j).1.subst τ, (σ j).2.subst τ))
      (eσ.map fun p => (vnSubstCap p.1 eτ, vnSubstCap p.2 eτ)) := by
  induction eσ generalizing σ with
  | nil => trivial
  | cons e r ih =>
    rcases e with ⟨s1, s2⟩
    have hw1 : s1.width ≤ eτ.length := le_trans (le_trans (le_fastMax_left _ _) (le_fastMax_left _ _)) hw
    have hw2 : s2.width ≤ eτ.length := le_trans (le_trans (le_fastMax_right _ _) (le_fastMax_left _ _)) hw
    have hwr : vnEntriesMaxWidth r ≤ eτ.length := le_trans (le_fastMax_right _ _) hw
    exact ⟨⟨hσ.1.1.of_subst hτ hw1, hσ.1.2.of_subst hτ hw2⟩, ih hσ.2 hwr⟩

/-! ### `Ctx.Bounds.*` Wrappers on `VecNatSubstLe` -/

theorem VecNatSubstLe.of_bounds_same (w : ℕ) :
    VecNatSubstLe QL.Named.Library.Poly.QL.Ctx.Bounds.same.xdata (vnSelfEntries w) :=
  VecNatSubstLe.of_self w

theorem VecNatSubstLe.of_bounds_of_parts (w : ℕ) :
    VecNatSubstLe QL.Named.Library.Poly.QL.Ctx.Bounds.of_parts.xdata (vnSelfEntries w) :=
  VecNatSubstLe.of_self w

theorem VecNatSubstLe.of_bounds_refl (w : ℕ) :
    VecNatSubstLe QL.Named.Library.Poly.QL.Ctx.Bounds.refl.xdata (vnSelfEntries w) :=
  VecNatSubstLe.of_self w

theorem VecNatSubstLe.of_bounds_toOver {σ : ℕ → Pol × Pol} {p : Pol} {w : ℕ}
    {sP s01 s02 : VecNatSummary} {rest : List (VecNatSummary × VecNatSummary)}
    (hP : VecNatPolLe p sP) (hσ : VecNatSubstLe σ ((s01, s02) :: rest)) :
    VecNatSubstLe (QL.Named.Library.Poly.QL.Ctx.Bounds.toOver.xdata σ p)
      (((sP, vnAddCap sP s02) :: (s01, s02) :: rest).take w) :=
  VecNatSubstLe.of_cons_take hP hσ

theorem VecNatSubstLe.of_bounds_older {σ : ℕ → Pol × Pol} {es : List (VecNatSummary × VecNatSummary)}
    (h : VecNatSubstLe σ es) :
    VecNatSubstLe (QL.Named.Library.Poly.QL.Ctx.Bounds.older.xdata σ)
      (es.map fun p => (vnShiftCap p.1, vnShiftCap p.2)) :=
  VecNatSubstLe.of_shift h

theorem VecNatSubstLe.of_bounds_trans {σ τ : ℕ → Pol × Pol}
    {eτ eσ : List (VecNatSummary × VecNatSummary)}
    (hτ : VecNatSubstLe τ eτ) (hσ : VecNatSubstLe σ eσ) (hw : vnEntriesMaxWidth eτ ≤ eσ.length) :
    VecNatSubstLe (QL.Named.Library.Poly.QL.Ctx.Bounds.trans.xdata σ τ)
      (eτ.map fun p => (vnSubstCap p.1 eσ, vnSubstCap p.2 eσ)) := by
  unfold QL.Named.Library.Poly.QL.Ctx.Bounds.trans.xdata QL.Named.keep
  exact VecNatSubstLe.of_recall 128 (VecNatSubstLe.of_trans hτ hσ hw)

theorem VecNatSubstLe.of_bounds_of_sz {p : Pol} {w : ℕ} {s : VecNatSummary} (hp : VecNatPolLe p s) :
    VecNatSubstLe (QL.Named.Library.Poly.QL.Ctx.Bounds.of_sz.xdata p) (List.replicate w (s, s)) :=
  VecNatSubstLe.of_const w hp hp

theorem VecNatSubstLe.of_bounds_pull {σ : ℕ → Pol × Pol} {es : List (VecNatSummary × VecNatSummary)}
    (h : VecNatSubstLe σ es) :
    VecNatSubstLe (QL.Named.Library.Poly.QL.Ctx.Bounds.pull.xdata σ) es := h

/-! ### `VecNatPolPair2Le` -/

/-- Split per-variable exact-`Nat` pair invariant bounding `x.1.2` by `s1` and `x.2` by `s2`. -/
structure VecNatPolPair2Le (x : (BinaryTree × Pol) × Pol) (s1 s2 : VecNatSummary) : Prop where
  p12 : VecNatPolLe x.1.2 s1
  p2  : VecNatPolLe x.2 s2

theorem VecNatPolPair2Le.p12_proj (x : (BinaryTree × Pol) × Pol) {s1 s2 : VecNatSummary}
    (h : VecNatPolPair2Le x s1 s2) : VecNatPolLe (proj12 x) s1 := h.p12

theorem VecNatPolPair2Le.p2_proj (x : (BinaryTree × Pol) × Pol) {s1 s2 : VecNatSummary}
    (h : VecNatPolPair2Le x s1 s2) : VecNatPolLe (proj2 x) s2 := h.p2

theorem VecNatPolPair2Le.of_eq {x y : (BinaryTree × Pol) × Pol} {s1 s2 : VecNatSummary}
    (heq : x = y) (h : VecNatPolPair2Le y s1 s2) : VecNatPolPair2Le x s1 s2 := heq ▸ h

theorem VecNatPolPair2Le.unary_of_eq {h1 h2 : Pol → (BinaryTree × Pol) × Pol} {s s1 s2 : VecNatSummary}
    (heq : h1 = h2) (hh : ∀ q, VecNatPolLe q s → VecNatPolPair2Le (h2 q) s1 s2) :
    ∀ q, VecNatPolLe q s → VecNatPolPair2Le (h1 q) s1 s2 := heq ▸ hh

theorem VecNatPolPair2Le.mono_le {x : (BinaryTree × Pol) × Pol} {a1 b1 a2 b2 : VecNatSummary}
    (h : VecNatPolPair2Le x a1 a2) (h1 : a1.Le b1) (h2 : a2.Le b2) :
    VecNatPolPair2Le x b1 b2 :=
  ⟨h.p12.mono_le h1, h.p2.mono_le h2⟩

theorem VecNatPolPair2Le.of_logPair2 {x : (BinaryTree × Pol) × Pol} {ls1 ls2 : LogSummary}
    (h : LogPolPair2Le x ls1 ls2) :
    VecNatPolPair2Le x (VecNatSummary.ofLogSummary ls1) (VecNatSummary.ofLogSummary ls2) :=
  ⟨VecNatPolLe.of_logPolLe h.p12, VecNatPolLe.of_logPolLe h.p2⟩

end QL.MLKEMn256
