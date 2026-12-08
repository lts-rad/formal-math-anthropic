/-
Copyright (c) 2026. All rights reserved.
-/
import QL.MLKEMn256.SmallJ.LogTight

/-!
# Linear / Closed-Form Upper Bounds on Elementary `LogSummary` Caps

Provides `LogSummary.Le` and 1-line upper bounds on `lAddCap`, `lMaxCap`, `lMulCap`,
`lShiftCap`, `lPowCap`, `lPowerCap`, `lSubstCap`, and `lConsCap` so composite caps
(`lUnPowXCoreCap`, `lUnaryExtOutCap`, `lPolValXCore{12,2}Cap`, `lThreeBinaryOfBdCap`,
`lUnaryOfSzPolCap`, `lUnaryDgsParsPolCap`) collapse to single-struct O(1) expressions
that evaluate in ~100 kernel heartbeats instead of ~500,000 heartbeats.
-/

namespace QL.MLKEMn256

/-! ## 1. `fastSize` / `Nat.size` Elementary Bounds -/

theorem size_le_div4 (n : ℕ) : n.size ≤ n / 4 + 4 := by
  have h1 : n < 4 * (n / 4 + 1) := by omega
  have h2 : n / 4 + 1 < 2 ^ (n / 4 + 1).size := Nat.lt_size_self _
  have h3 : n < 2 ^ ((n / 4 + 1).size + 2) := by rw [pow_add]; omega
  have h4 : n.size ≤ (n / 4 + 1).size + 2 := Nat.size_le.mpr h3
  have h5 : (n / 4 + 1).size ≤ n / 4 + 1 := Nat.size_le_self _
  omega

theorem fastSize_eq_size (n : ℕ) : fastSize n = n.size := by
  have aux : ∀ {n k a b : ℕ}, (n ≤ k → a = n.size) → (k < n → b = n.size) →
      cond (Nat.ble n k) a b = n.size := by
    intro n k a b h1 h2
    cases h : Nat.ble n k
    · simp only [Bool.cond_false]
      exact h2 (Nat.lt_of_not_ge fun hle => by have ht := Nat.ble_eq.mpr hle; rw [h] at ht; cases ht)
    · simp only [Bool.cond_true]; exact h1 (Nat.ble_eq.mp h)
  have ge_size : ∀ {m k : ℕ}, 2 ^ k ≤ m → k + 1 ≤ m.size := fun {m k} h => by
    by_contra hlt
    have hle : m.size ≤ k := by omega
    have hlt2 : m < 2 ^ m.size := Nat.lt_size_self m
    have hpow : 2 ^ m.size ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hle
    omega
  unfold fastSize
  repeat (any_goals refine aux (fun _ => ?_) (fun _ => ?_))
  all_goals first
    | rfl
    | (symm; exact le_antisymm (Nat.size_le.mpr (by omega)) (by omega))
    | (symm; exact le_antisymm (Nat.size_le.mpr (by omega)) (ge_size (by omega)))

theorem fastSize_le_div4 (n : ℕ) : fastSize n ≤ n / 4 + 4 := by
  rw [fastSize_eq_size]; exact size_le_div4 n

theorem fastSize_le_self (n : ℕ) : fastSize n ≤ n := by
  rw [fastSize_eq_size]; exact Nat.size_le_self n

theorem fastSize_mono {a b : ℕ} (h : a ≤ b) : fastSize a ≤ fastSize b := by
  rw [fastSize_eq_size, fastSize_eq_size]; exact Nat.size_le_size h

theorem fastSize_le_of_le_const {n c k : ℕ} (h : n ≤ c) (hc : c.size ≤ k) : fastSize n ≤ k := by
  rw [fastSize_eq_size]; exact le_trans (Nat.size_le_size h) hc

/-! ## 2. Componentwise `LogSummary.Le` -/

structure LogSummary.Le (a b : LogSummary) : Prop where
  eb : a.eb ≤ b.eb
  width : a.width ≤ b.width
  ed : a.ed ≤ b.ed
  count : a.count ≤ b.count
  tiers : a.tiers ≤ b.tiers

instance (a b : LogSummary) : Decidable (a.Le b) :=
  if h : a.eb ≤ b.eb ∧ a.width ≤ b.width ∧ a.ed ≤ b.ed ∧ a.count ≤ b.count ∧ a.tiers ≤ b.tiers
  then isTrue ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  else isFalse fun hle => h ⟨hle.eb, hle.width, hle.ed, hle.count, hle.tiers⟩

theorem LogSummary.Le.refl (a : LogSummary) : a.Le a :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem LogSummary.Le.trans {a b c : LogSummary} (h1 : a.Le b) (h2 : b.Le c) : a.Le c :=
  ⟨h1.eb.trans h2.eb, h1.width.trans h2.width, h1.ed.trans h2.ed,
   h1.count.trans h2.count, h1.tiers.trans h2.tiers⟩

theorem LogPolLe.mono_le {P : QL.Pol} {a b : LogSummary} (h : LogPolLe P a) (hle : a.Le b) :
    LogPolLe P b :=
  h.mono hle.eb hle.width hle.ed hle.count hle.tiers

theorem LogSubstLe.mono_le {σ : ℕ → QL.Pol × QL.Pol} {w : ℕ} {a b : LogSummary}
    (h : LogSubstLe σ w a) (hle : a.Le b) : LogSubstLe σ w b :=
  fun j hj => ⟨(h j hj).1.mono_le hle, (h j hj).2.mono_le hle⟩

/-! ## 3. Elementary Monotonicity / Upper-Bound Lemmas (`tiers ≤ 3`) -/

theorem sumBitsExp_le_of_tiers {eb n k : ℕ} (hn : n ≤ k) :
    sumBitsExp eb n ≤ max eb (15 * (k * k) + 3 * k).size + 1 := by
  unfold sumBitsExp
  rw [fastMax_eq_max, fastSize_eq_size]
  have h1 : Nat.add (Nat.mul 15 (Nat.mul n n)) (Nat.mul 3 n) ≤ 15 * (k * k) + 3 * k := by
    change 15 * (n * n) + 3 * n ≤ 15 * (k * k) + 3 * k
    have hmul : n * n ≤ k * k := Nat.mul_le_mul hn hn
    omega
  have hsz := Nat.size_le_size h1
  change max eb _ + 1 ≤ _
  omega

theorem lMaxS_le {a b : LogSummary} :
    (LogSummary.max a b).Le
      ⟨max a.eb b.eb, max a.width b.width, max a.ed b.ed, max a.count b.count, max a.tiers b.tiers⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [LogSummary.max] <;> simp only [fastMax_eq_max] <;> exact le_rfl

theorem lAddCap_le_of_tiers3 {a b : LogSummary} (ha : a.tiers ≤ 3) (hb : b.tiers ≤ 3) :
    (lAddCap a b).Le
      ⟨max a.eb b.eb + 11, max a.width b.width, max a.ed b.ed, max (max a.count b.count) 256, 3⟩ := by
  have h1 := sumBitsExp_le_of_tiers (eb := fastMax a.eb b.eb) (n := Nat.add a.tiers b.tiers) (k := 6) (by
    change a.tiers + b.tiers ≤ 6; omega)
  have hsz : (15 * (6 * 6) + 3 * 6).size = 10 := by decide
  rw [hsz, fastMax_eq_max] at h1
  refine ⟨?_, ?_, ?_, ?_, le_rfl⟩
  · dsimp only [lAddCap]; simp only [fastMax_eq_max]; omega
  · dsimp only [lAddCap]; rw [fastMax_eq_max]
  · dsimp only [lAddCap]; rw [fastMax_eq_max]
  · dsimp only [lAddCap]; simp only [fastMax_eq_max]; exact le_rfl

theorem lMaxCap_le_of_tiers3 {a b : LogSummary} (ha : a.tiers ≤ 3) (hb : b.tiers ≤ 3) :
    (lMaxCap a b).Le
      ⟨max a.eb b.eb + 11, max a.width b.width, max a.ed b.ed, max (max a.count b.count) 256, 3⟩ := by
  have h1 := sumBitsExp_le_of_tiers (eb := Nat.add (fastMax (fastMax a.eb b.eb) 2) 1)
    (n := Nat.add a.tiers b.tiers) (k := 6) (by change a.tiers + b.tiers ≤ 6; omega)
  have hsz : (15 * (6 * 6) + 3 * 6).size = 10 := by decide
  rw [hsz, fastMax_eq_max, fastMax_eq_max] at h1
  refine ⟨?_, ?_, ?_, ?_, le_rfl⟩
  · dsimp only [lMaxCap]; simp only [fastMax_eq_max]; change _ ≤ max (max (max a.eb b.eb) 2 + 1) 10 + 1 at h1; omega
  · dsimp only [lMaxCap]; rw [fastMax_eq_max]
  · dsimp only [lMaxCap]; rw [fastMax_eq_max]
  · dsimp only [lMaxCap]; simp only [fastMax_eq_max]; exact le_rfl

theorem lMulCap_le_of_tiers3 {a b : LogSummary} (ha : a.tiers ≤ 3) (hb : b.tiers ≤ 3) :
    (lMulCap a b).Le
      ⟨max a.eb b.eb + 12, max a.width b.width, max a.ed b.ed + 1, max (max a.count b.count) 256, 3⟩ := by
  have h1 := sumBitsExp_le_of_tiers (eb := Nat.add (fastMax (Nat.add (fastMax a.eb b.eb) 1) 2) 1)
    (n := Nat.mul a.tiers b.tiers) (k := 9) (by change a.tiers * b.tiers ≤ 9; exact Nat.mul_le_mul ha hb)
  have hsz : (15 * (9 * 9) + 3 * 9).size = 11 := by decide
  rw [hsz, fastMax_eq_max, fastMax_eq_max] at h1
  refine ⟨?_, ?_, ?_, ?_, le_rfl⟩
  · dsimp only [lMulCap]; simp only [fastMax_eq_max]; change _ ≤ max (max (max a.eb b.eb + 1) 2 + 1) 11 + 1 at h1; omega
  · dsimp only [lMulCap]; rw [fastMax_eq_max]
  · dsimp only [lMulCap]; simp only [fastMax_eq_max, Nat.add_eq]; omega
  · dsimp only [lMulCap]; simp only [fastMax_eq_max]; exact le_rfl

theorem lShiftCap_le (a : LogSummary) :
    (lShiftCap a).Le ⟨a.eb, a.width + 1, a.ed, a.count, a.tiers⟩ :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem lPowCap_le_of_tiers3 {a : LogSummary} (ha : a.tiers ≤ 3) (ek : ℕ) :
    (lPowCap a ek).Le ⟨ek + a.eb + 11, a.width, ek + a.ed, max a.count 256, 3⟩ := by
  have hts : fastSize a.tiers ≤ 2 := fastSize_le_of_le_const ha (by decide)
  have hts8 : fastSize (Nat.add (fastSize a.tiers) 8) ≤ 4 :=
    fastSize_le_of_le_const (by change fastSize a.tiers + 8 ≤ 10; omega) (by decide)
  have h1 := sumBitsExp_le_of_tiers
    (eb := Nat.add (fastMax (Nat.add ek (Nat.add (fastMax a.eb (fastSize (Nat.add (fastSize a.tiers) 8))) 1)) 2) 1)
    (n := a.tiers) (k := 3) ha
  have hsz : (15 * (3 * 3) + 3 * 3).size = 8 := by decide
  rw [hsz, fastMax_eq_max, fastMax_eq_max] at h1
  refine ⟨?_, le_rfl, ?_, ?_, by dsimp only [lPowCap]; rw [fastMax_eq_max]; omega⟩
  · dsimp only [lPowCap]; simp only [fastMax_eq_max]
    change _ ≤ max (max (ek + (max a.eb (fastSize (Nat.add (fastSize a.tiers) 8)) + 1)) 2 + 1) 8 + 1 at h1
    omega
  · dsimp only [lPowCap]; simp only [Nat.add_eq]; omega
  · dsimp only [lPowCap]; simp only [fastMax_eq_max]; exact le_rfl

theorem lPowerCap_le_of_tiers3 {s : LogSummary} (hs : s.tiers ≤ 3) (ed₀ : ℕ) :
    (lPowerCap s ed₀).Le
      ⟨ed₀ + max s.eb (s.width / 4 + s.ed) + 18, s.width, ed₀ + s.ed + 1, max (max s.count (2 * s.width)) 256, 3⟩ := by
  have hts : fastSize s.tiers ≤ 2 := fastSize_le_of_le_const hs (by decide)
  have hts8 : fastSize (fastSize s.tiers + 8) ≤ 4 :=
    fastSize_le_of_le_const (by omega : fastSize s.tiers + 8 ≤ 10) (by decide)
  have hts2 : fastSize (fastSize s.tiers + 2) ≤ 3 :=
    fastSize_le_of_le_const (by omega : fastSize s.tiers + 2 ≤ 4) (by decide)
  have hw : fastSize (max s.width 1) ≤ s.width / 4 + 5 := by
    have := fastSize_le_div4 (max s.width 1); omega
  have hsum := sumBitsExp_le_of_tiers
    (eb := Nat.add (fastMax (Nat.add (fastMax
      (Nat.add (fastMax (Nat.add ed₀ (Nat.add (fastMax s.eb (fastSize (Nat.add (fastSize s.tiers) 8))) 1)) 2) 1)
      (Nat.add (fastMax (Nat.add ed₀ (fastSize (Nat.add (Nat.add (fastMax (Nat.add (fastMax s.eb (fastSize (Nat.add (fastSize s.tiers) 2))) 1)
        (fastMax (Nat.add (fastSize (fastMax s.width 1)) s.ed) 1)) 2) 6))) 2) 1)) 1) 2) 1)
    (n := s.tiers) (k := 3) hs
  have hsz : (15 * (3 * 3) + 3 * 3).size = 8 := by decide
  rw [hsz] at hsum
  simp only [fastMax_eq_max, Nat.add_eq, Nat.mul_eq] at hsum
  have heLog := fastSize_le_div4
    (max (max s.eb (fastSize (fastSize s.tiers + 2)) + 1) (max (fastSize (max s.width 1) + s.ed) 1) + 2 + 6)
  refine ⟨?_, le_rfl, ?_, ?_, ?_⟩
  · dsimp only [lPowerCap]; simp only [fastMax_eq_max, Nat.add_eq, Nat.mul_eq]; omega
  · dsimp only [lPowerCap]; simp only [Nat.add_eq]; omega
  · dsimp only [lPowerCap]; simp only [fastMax_eq_max, Nat.mul_eq]; exact le_rfl
  · dsimp only [lPowerCap]; rw [fastMax_eq_max]; omega

private theorem lSubstCap_aux (s sσ sp : LogSummary) (hs : s.tiers ≤ 3) (hσ : sσ.tiers ≤ 3)
    (hsp_eb : sp.eb ≤ s.ed + max sσ.eb (sσ.width / 4 + sσ.ed) + 18)
    (hsp_w : sp.width ≤ sσ.width)
    (hsp_ed : sp.ed ≤ s.ed + sσ.ed + 1)
    (hsp_c : sp.count ≤ max (max sσ.count (2 * sσ.width)) 256) :
    let n := fastMax sσ.tiers 3
    let step := fastSumBits 2 (Nat.mul n n)
    let eb_sm := Nat.add (fastSize s.width) (Nat.add (fastMax sp.eb (fastSize step)) 1)
    let ed_sm := Nat.add (fastSize s.width) sp.ed
    let n_lg := fastMax n 3
    let nn := Nat.add n_lg n_lg
    let lg_step := Nat.add 2 (Nat.add (Nat.mul 15 (Nat.mul nn nn)) (Nat.mul 3 nn))
    let eb_lg := Nat.add (fastMax eb_sm (fastSize (Nat.mul s.count lg_step))) 1
    let eb_st := sumBitsExp (Nat.add (fastMax (Nat.add (fastMax s.eb eb_lg) 1) 2) 1) (Nat.mul 1 n_lg)
    (LogSummary.mk (sumBitsExp eb_st (Nat.mul s.tiers 3)) sp.width ed_sm (fastMax sp.count 256) 3).Le
      ⟨max s.eb (s.width / 4 + s.ed + max sσ.eb (sσ.width / 4 + sσ.ed) + s.count / 4) + 38,
       sσ.width,
       s.width / 4 + s.ed + sσ.ed + 6,
       max (max sσ.count (2 * sσ.width)) 256,
       3⟩ := by
  have hn : fastMax sσ.tiers 3 = 3 := by rw [fastMax_eq_max]; omega
  have hstep_sz : fastSize (fastSumBits 2 (Nat.mul 3 3)) = 11 := by decide
  have hn_lg : fastMax 3 3 = 3 := by decide
  have hlg_step : Nat.add 2 (Nat.add (Nat.mul 15 (Nat.mul (Nat.add 3 3) (Nat.add 3 3)))
      (Nat.mul 3 (Nat.add 3 3))) = 560 := by decide
  have hsw : fastSize s.width ≤ s.width / 4 + 4 := fastSize_le_div4 s.width
  have hsc : fastSize (Nat.mul s.count 560) ≤ s.count / 4 + 14 := by
    rw [fastSize_eq_size]
    change (s.count * 560).size ≤ s.count / 4 + 14
    have h1 : s.count * 560 < 2 ^ (s.count.size + 10) := by
      have hc : s.count < 2 ^ s.count.size := Nat.lt_size_self s.count
      rw [pow_add]
      calc s.count * 560 ≤ s.count * 1024 := Nat.mul_le_mul_left _ (by decide)
        _ < 2 ^ s.count.size * 1024 := Nat.mul_lt_mul_of_pos_right hc (by decide)
    have h2 : (s.count * 560).size ≤ s.count.size + 10 := Nat.size_le.mpr h1
    have h3 : s.count.size ≤ s.count / 4 + 4 := size_le_div4 s.count
    omega
  dsimp only []
  rw [hn, hstep_sz, hn_lg, hlg_step]
  have hsum1 := sumBitsExp_le_of_tiers
    (eb := Nat.add (fastMax (Nat.add (fastMax s.eb
      (Nat.add (fastMax (Nat.add (fastSize s.width) (Nat.add (fastMax sp.eb 11) 1))
        (fastSize (Nat.mul s.count 560))) 1)) 1) 2) 1)
    (n := Nat.mul 1 3) (k := 3) (by decide)
  have hsum2 := sumBitsExp_le_of_tiers
    (eb := sumBitsExp (Nat.add (fastMax (Nat.add (fastMax s.eb
      (Nat.add (fastMax (Nat.add (fastSize s.width) (Nat.add (fastMax sp.eb 11) 1))
        (fastSize (Nat.mul s.count 560))) 1)) 1) 2) 1) (Nat.mul 1 3))
    (n := Nat.mul s.tiers 3) (k := 9) (by change s.tiers * 3 ≤ 9; omega)
  have hsz3 : (15 * (3 * 3) + 3 * 3).size = 8 := by decide
  have hsz9 : (15 * (9 * 9) + 3 * 9).size = 11 := by decide
  rw [hsz3] at hsum1; rw [hsz9] at hsum2
  simp only [fastMax_eq_max, Nat.add_eq] at hsum1 hsum2
  refine ⟨?_, hsp_w, ?_, ?_, le_rfl⟩
  · dsimp only []; simp only [fastMax_eq_max, Nat.add_eq]; omega
  · dsimp only []; simp only [Nat.add_eq]; omega
  · dsimp only []; rw [fastMax_eq_max]; omega

theorem lSubstCap_le_of_tiers3 {s sσ : LogSummary} (hs : s.tiers ≤ 3) (hσ : sσ.tiers ≤ 3) :
    (lSubstCap s sσ).Le
      ⟨max s.eb (s.width / 4 + s.ed + max sσ.eb (sσ.width / 4 + sσ.ed) + s.count / 4) + 38,
       sσ.width,
       s.width / 4 + s.ed + sσ.ed + 6,
       max (max sσ.count (2 * sσ.width)) 256,
       3⟩ := by
  have hp := lPowerCap_le_of_tiers3 hσ s.ed
  exact lSubstCap_aux s sσ (lPowerCap sσ s.ed) hs hσ hp.eb hp.width hp.ed hp.count

theorem lMaxS_le_mono {a b a' b' : LogSummary} (ha : a.Le a') (hb : b.Le b') :
    (LogSummary.max a b).Le
      ⟨max a'.eb b'.eb, max a'.width b'.width, max a'.ed b'.ed, max a'.count b'.count, max a'.tiers b'.tiers⟩ := by
  refine lMaxS_le.trans ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact max_le_max ha.eb hb.eb
  · exact max_le_max ha.width hb.width
  · exact max_le_max ha.ed hb.ed
  · exact max_le_max ha.count hb.count
  · exact max_le_max ha.tiers hb.tiers

theorem lConsCap_le_of_tiers3 {p τ : LogSummary} (hp : p.tiers ≤ 3) (hτ : τ.tiers ≤ 3) :
    (lConsCap p τ).Le
      ⟨max p.eb τ.eb + 11, max p.width τ.width, max p.ed τ.ed, max (max p.count τ.count) 256, 3⟩ := by
  have h1 := lAddCap_le_of_tiers3 hp hτ
  have h2 := lMaxS_le_mono (LogSummary.Le.refl τ) h1
  have h3 := lMaxS_le_mono (LogSummary.Le.refl p) h2
  dsimp only [lConsCap]
  refine h3.trans (by constructor <;> (dsimp only []; omega))

/-! ## 4. Monotonicity-Composed Upper Bounds (Zero Nested `l*Cap` on RHS!) -/

theorem nat_div_eq_hdiv (a b : ℕ) : Nat.div a b = a / b := rfl

theorem lAddCap_le_mono {a b a' b' : LogSummary}
    (ha : a.Le a') (hb : b.Le b') (ha' : a'.tiers ≤ 3) (hb' : b'.tiers ≤ 3) :
    (lAddCap a b).Le
      ⟨max a'.eb b'.eb + 11, max a'.width b'.width, max a'.ed b'.ed, max (max a'.count b'.count) 256, 3⟩ := by
  refine (lAddCap_le_of_tiers3 (ha.tiers.trans ha') (hb.tiers.trans hb')).trans ⟨?_, ?_, ?_, ?_, le_rfl⟩
  · exact Nat.add_le_add_right (max_le_max ha.eb hb.eb) 11
  · exact max_le_max ha.width hb.width
  · exact max_le_max ha.ed hb.ed
  · exact max_le_max_right 256 (max_le_max ha.count hb.count)

theorem lMaxCap_le_mono {a b a' b' : LogSummary}
    (ha : a.Le a') (hb : b.Le b') (ha' : a'.tiers ≤ 3) (hb' : b'.tiers ≤ 3) :
    (lMaxCap a b).Le
      ⟨max a'.eb b'.eb + 11, max a'.width b'.width, max a'.ed b'.ed, max (max a'.count b'.count) 256, 3⟩ := by
  refine (lMaxCap_le_of_tiers3 (ha.tiers.trans ha') (hb.tiers.trans hb')).trans ⟨?_, ?_, ?_, ?_, le_rfl⟩
  · exact Nat.add_le_add_right (max_le_max ha.eb hb.eb) 11
  · exact max_le_max ha.width hb.width
  · exact max_le_max ha.ed hb.ed
  · exact max_le_max_right 256 (max_le_max ha.count hb.count)

theorem lMulCap_le_mono {a b a' b' : LogSummary}
    (ha : a.Le a') (hb : b.Le b') (ha' : a'.tiers ≤ 3) (hb' : b'.tiers ≤ 3) :
    (lMulCap a b).Le
      ⟨max a'.eb b'.eb + 12, max a'.width b'.width, max a'.ed b'.ed + 1, max (max a'.count b'.count) 256, 3⟩ := by
  refine (lMulCap_le_of_tiers3 (ha.tiers.trans ha') (hb.tiers.trans hb')).trans ⟨?_, ?_, ?_, ?_, le_rfl⟩
  · exact Nat.add_le_add_right (max_le_max ha.eb hb.eb) 12
  · exact max_le_max ha.width hb.width
  · exact Nat.add_le_add_right (max_le_max ha.ed hb.ed) 1
  · exact max_le_max_right 256 (max_le_max ha.count hb.count)

theorem lShiftCap_le_mono {a a' : LogSummary} (ha : a.Le a') :
    (lShiftCap a).Le ⟨a'.eb, a'.width + 1, a'.ed, a'.count, a'.tiers⟩ :=
  (lShiftCap_le a).trans ⟨ha.eb, Nat.add_le_add_right ha.width 1, ha.ed, ha.count, ha.tiers⟩

theorem lPowCap_le_mono {a a' : LogSummary} (ha : a.Le a') (ha' : a'.tiers ≤ 3) (ek : ℕ) :
    (lPowCap a ek).Le ⟨ek + a'.eb + 11, a'.width, ek + a'.ed, max a'.count 256, 3⟩ := by
  refine (lPowCap_le_of_tiers3 (ha.tiers.trans ha') ek).trans ⟨?_, ha.width, ?_, ?_, le_rfl⟩
  · exact Nat.add_le_add_right (Nat.add_le_add_left ha.eb ek) 11
  · exact Nat.add_le_add_left ha.ed ek
  · exact max_le_max_right 256 ha.count

theorem lSubstCap_le_mono {s sσ s' sσ' : LogSummary}
    (hs : s.Le s') (hσ : sσ.Le sσ') (hs' : s'.tiers ≤ 3) (hσ' : sσ'.tiers ≤ 3) :
    (lSubstCap s sσ).Le
      ⟨max s'.eb (s'.width / 4 + s'.ed + max sσ'.eb (sσ'.width / 4 + sσ'.ed) + s'.count / 4) + 38,
       sσ'.width,
       s'.width / 4 + s'.ed + sσ'.ed + 6,
       max (max sσ'.count (2 * sσ'.width)) 256,
       3⟩ := by
  refine (lSubstCap_le_of_tiers3 (hs.tiers.trans hs') (hσ.tiers.trans hσ')).trans ⟨?_, hσ.width, ?_, ?_, le_rfl⟩
  · have hsw := Nat.div_le_div_right (c := 4) hs.width
    have hσw := Nat.div_le_div_right (c := 4) hσ.width
    have hsc := Nat.div_le_div_right (c := 4) hs.count
    have h1 := hs.eb; have h2 := hs.ed; have h3 := hσ.eb; have h4 := hσ.ed
    dsimp only []
    omega
  · have hsw := Nat.div_le_div_right (c := 4) hs.width
    have h2 := hs.ed; have h4 := hσ.ed
    dsimp only []
    omega
  · have h3 := hσ.count; have h4 := hσ.width
    dsimp only []
    omega

theorem lConsCap_le_mono {p τ p' τ' : LogSummary}
    (hp : p.Le p') (hτ : τ.Le τ') (hp' : p'.tiers ≤ 3) (hτ' : τ'.tiers ≤ 3) :
    (lConsCap p τ).Le
      ⟨max p'.eb τ'.eb + 11, max p'.width τ'.width, max p'.ed τ'.ed, max (max p'.count τ'.count) 256, 3⟩ := by
  refine (lConsCap_le_of_tiers3 (hp.tiers.trans hp') (hτ.tiers.trans hτ')).trans ⟨?_, ?_, ?_, ?_, le_rfl⟩
  · exact Nat.add_le_add_right (max_le_max hp.eb hτ.eb) 11
  · exact max_le_max hp.width hτ.width
  · exact max_le_max hp.ed hτ.ed
  · exact max_le_max_right 256 (max_le_max hp.count hτ.count)

theorem lSumHeadCap_le_mono {s s' : LogSummary} (hs : s.Le s') :
    (lSumHeadCap s).Le ⟨max (max s'.eb s'.ed + 1) (s'.count / 4 + 10) + 1, max s'.width 2, s'.ed, 256, s'.tiers⟩ := by
  have hc1 : fastSize (s.count + 1) ≤ s.count / 4 + 5 := by
    have := fastSize_le_div4 (s.count + 1); omega
  have hc2 : fastSize (fastSize (s.count + 1) + 3) ≤ s.count / 4 + 10 :=
    le_trans (fastSize_le_self _) (by omega)
  have h1 := hs.eb; have h2 := hs.width; have h3 := hs.ed; have h4 := hs.count; have h5 := hs.tiers
  refine ⟨?_, ?_, h3, le_rfl, h5⟩
  · dsimp only [lSumHeadCap]; simp only [fastMax_eq_max, Nat.add_eq]; omega
  · dsimp only [lSumHeadCap]; simp only [fastMax_eq_max]; omega

end QL.MLKEMn256
