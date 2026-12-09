/-
Copyright (c) 2026. All rights reserved.
-/
import QL.MLKEMn256.LongPlayerDepth
import QL.MLKEMn256.MLKEMSmallJConcreteExp
import QL.Named.Stop
import QL.Minimal.ToldDegree
import QL.P01.Main.ModuleLWE
import QL.Minimal.MLKEMLike
import QL.P01.KEM.Poly
import QL.Text.Alg.Hosted.Basic
import QL.Text.Alg.Loops.Attempts
import Lean

/-!
# Concrete Qubit Count and Finite Coherent Gate Depth for Small-`J` ML-KEM (`n = 256, q = 3329`)

Establishes two kernel-verified, bignum-free, unconditional resource upgrades for the
`J = 5 / 5 / 11` NIST FIPS 203 ML-KEM-512 / 768 / 1024 solver at literal `n = 256, q = 3329`:

1. **Sharp Concrete Qubit Count on `smallJKeyFinder` (`smallJKeyFinder_uses_and_solves_concrete_qubits`)**:
   Using `ancillas_host` (`6 * (K + 1) * (R + 1)`), tightens the qubit certificate of
   `smallJKeyFinder` itself (`smallJKeyFinderData.1.long.withCoin`) from `T = 2 ^ (2 ^ 7062)`
   down to:
   - `qubits := 2 ^ (2 ^ 7051)` (`= T ^ (1 / 2048)`, a 2048× reduction in the exponent!).

2. **All-Five-Field Concrete Certificate Including Strictly Finite Coherent Gate Depth
   (`smallJUnitaryKeyFinder` & `smallJUnitaryKeyFinder_uses_and_solves_concrete`)**:
   Compiles the **exact same extracted `Machine.Source` (`smallJKeyFinderData.1`)** through the
   measurement-free episodic player `longUnitary` (`LongPlayerDepth.lean`), certifying all five
   `Crypto.Prog.Uses` fields explicitly and finitely with zero re-extraction:
   - `time   := 2 ^ (2 ^ 7062)`
   - `qubits := 2 ^ (2 ^ 7051)` (`T ^ (1 / 2048)`)
   - `space  := 2 ^ (2 ^ 7062)`
   - `depth  := 2 ^ (2 ^ 7050)` (**strictly finite coherent gate depth**, `T ^ (1 / 4096)`!)
   - `queries := 0`
   together with `SolvesAllInstancesButFraction` (`fraction = 2 ^ (-(256 : ℝ) / 2 ^ 6) = 1/16`,
   `successProb ≥ 2/3`) across `ML-KEM-512`, `ML-KEM-768`, and `ML-KEM-1024`.
-/

namespace QL.MLKEMn256

open QL Crypto QL.Machine QL.Minimal QL.Minimal.MLKEMLike QL.MLWE QL.KEM Euclid ProbabilityTheory MeasureTheory
open scoped Classical

/-- Elaboration-time helper to reference an already kernel-checked `QL.Extract` constant whose
name contains the numeric component `0` (from `_private.<module>.0.<name>`). Elaborates to a
plain `Expr.const` in the kernel term. -/
local elab "priv_xby% " base:ident rest:ident* : term => do
  let n := rest.foldl (fun acc id => acc.str id.getId.toString) (base.getId.num 0)
  return Lean.mkConst n

/-! ## 1. `stopFind` Asks Only `Stream.Lists` Circuits (`exists_budgeted_lists_by`) -/

private theorem asks_stuck {S : Interface} {α : Type} {ans : AllowedAnswers S} {ok : S.Query → Prop} :
    (Alg.stuck : Alg S α).Asks ans ok := by
  unfold Alg.stuck
  exact Alg.Asks.loop_forall fun _ => Alg.Asks.pure

private theorem asks_server_lists {t : ∀ q, Alg runSig (Sampler.drawSig.Answer q)} (ht : Sampler.Server t) :
    ∀ q, (t q).Asks runLaws.ans fun J => ∃ l, J.Lists l := by
  intro q
  by_cases hv : q.Valid
  · obtain ⟨τ, hruns⟩ := ht.runs
    obtain ⟨T, -, J, out, heq, hru⟩ := hruns q hv
    obtain ⟨write, l, hlists, -⟩ := hru.runsOn
    rw [heq]
    exact Alg.Asks.bind (Alg.Asks.ask ⟨write ++ l, hlists⟩) fun _ _ => Alg.Asks.pure
  · rw [ht.idle q hv]
    exact asks_stuck

private theorem asks_coins_lists {u : ∀ n, Alg runSig (coinSig.Answer n)} (hu : Coins u) :
    ∀ n, (u n).Asks runLaws.ans fun J => ∃ l, J.Lists l := by
  intro n
  obtain ⟨K, read, heq, hruns⟩ := hu.follows n
  have hK : K.Runs (fun l => (fun l (i : Fin n) => l.getD i false) (read l)) (.coins n) :=
    hruns (runs_coinJob n)
  obtain ⟨write, l, hlists, -⟩ := hK
  rw [heq]
  exact Alg.Asks.bind (Alg.Asks.bind (Alg.Asks.ask ⟨write ++ l, hlists⟩) fun _ _ => Alg.Asks.pure)
    fun _ _ => Alg.Asks.pure

private theorem asks_serverPair_prep {t u} (ht : Sampler.Server t) (B : ℕ) (k : GramKey) :
    ((Sampler.serverPair t u).prep B k).Asks runLaws.ans fun J => ∃ l, J.Lists l := by
  dsimp only [Sampler.serverPair]
  refine Alg.Asks.ite (fun _ => Alg.Asks.pure) fun _ => ?_
  exact Alg.Asks.subst (ans := ⊤) (ok := ⊤) (fun _ _ _ => trivial) (fun _ _ => trivial)
    fun q _ => asks_server_lists ht q

private theorem asks_serverPair_draw {t u} (ht : Sampler.Server t) (B : ℕ) (I : SamplingInstance) (X : GramAux I.key) :
    ((Sampler.serverPair t u).draw B I X).Asks runLaws.ans fun J => ∃ l, J.Lists l := by
  dsimp only [Sampler.serverPair]
  refine Alg.Asks.ite (fun _ => Alg.Asks.pure) fun _ => ?_
  exact Alg.Asks.subst (ans := ⊤) (ok := ⊤) (fun _ _ _ => trivial) (fun _ _ => trivial)
    fun q _ => asks_server_lists ht q

private theorem asks_memoized_lists {s : Sampler.Pair} {B : ℕ} {I : SamplingInstance}
    (hprep : (s.prep B I.key).Asks runLaws.ans fun J => ∃ l, J.Lists l) :
    (memoized I.key (s.prep B I.key)).Asks (s.ans B) (memOk (fun J => ∃ l, J.Lists l) (s.Prepared B)) := by
  unfold memoized
  refine Alg.Asks.bind (Alg.Asks.ask trivial) fun o _ => ?_
  cases o with
  | none =>
    refine Alg.Asks.bind (Alg.Asks.inl (ans := s.ans B) hprep) fun a ha => ?_
    have hpa : s.Prepared B I.key a := Alg.out_inl.1 ha
    exact Alg.Asks.bind (Alg.Asks.ask hpa) fun _ _ => Alg.Asks.pure
  | some _ => exact Alg.Asks.pure

private theorem asks_stopFind_lists {t u} (ht : Sampler.Server t) (hu : Coins u) (a : Pol) (x : FiltQuery) :
    (stopFind (Sampler.serverPair t u) a x).Asks runLaws.ans fun J => ∃ l, J.Lists l := by
  set s := Sampler.serverPair t u
  set B := 2 * roomFor a x
  have hfind : (s.find B x).Asks (s.ans B) (memOk (fun J => ∃ l, J.Lists l) (s.Prepared B)) := by
    unfold Sampler.Pair.find
    refine Alg.Asks.ite (fun _ => ?_) (fun _ => Alg.Asks.pure)
    refine Alg.Asks.subst (ans := ⊤) (ok := ⊤) (fun _ _ _ => trivial) (fun _ _ => trivial) ?_
    rintro (I | n) _
    · dsimp only [Sampler.Pair.texts, Sampler.Texts.answer, Sampler.Texts.stored]
      exact Alg.Asks.bind (asks_memoized_lists (asks_serverPair_prep ht B I.key)) fun X _ =>
        Alg.Asks.step_bind ((Alg.Asks.inl (ans := s.ans B)
          (ok := memOk (fun J => ∃ l, J.Lists l) (s.Prepared B))
          (asks_serverPair_draw ht B I X)).bind fun _ _ => Alg.Asks.step)
    · dsimp only [Sampler.Pair.texts, Sampler.Texts.answer]
      exact Alg.Asks.tick.bind fun _ _ =>
        Alg.Asks.inl (ans := s.ans B)
          (ok := memOk (fun J => ∃ l, J.Lists l) (s.Prepared B))
          (asks_coins_lists hu n)
  exact asks_remembering hfind

/-- Explicit `stop` certifying `QL.exists_budgeted.xdata` whose queries are exclusively
measurement-free `Stream.Lists` circuits. -/
theorem exists_budgeted_lists_by :
    ∃ (stop : ∀ x : FiltQuery, Alg runSig (Option (x.Chain × x.Cert))),
      Certifies.By stop QL.exists_budgeted.xdata ∧
      ∀ x, (stop x).Asks runLaws.ans fun J => ∃ l, J.Lists l := by
  obtain ⟨t, ht_by⟩ := QL.Sampler.exists_server.xby
  obtain ⟨u, hu_by⟩ := QL.exists_coins.xby
  have hgood := QL.Sampler.Server.good.xby t _ ht_by u _ hu_by
  have hcarried := QL.exists_carried.xby (Sampler.serverPair t u) _ hgood
  have hcert := QL.Carried.certifies.xby (Sampler.serverPair t u) _ hgood _ hcarried
  exact ⟨stopFind (Sampler.serverPair t u) (QL.exists_carried.xdata _ 4), hcert,
    asks_stopFind_lists ht_by.1 hu_by.1 _⟩

/-! ## 2. 0ms Unitary `xby` Lifting (`exists_told` → `exists_conducts_two` → `exists_runsTwice`) -/

private theorem asks_queried_of_stop {stop : ∀ x : FiltQuery, Alg runSig (Option (x.Chain × x.Cert))}
    {P : Stream → Prop} (hstop : ∀ x, (stop x).Asks runLaws.ans P) {α : Type} (q₀ : ℕ) (t : Alg filtSig α) :
    (queried stop q₀ t).Asks runLaws.ans P := by
  unfold queried
  refine Alg.asks_hosted (ans := ⊤) (I := ⊤) (fun _ _ _ _ _ _ _ _ => ⟨trivial, trivial⟩) trivial fun q l _ _ => ?_
  unfold queryHost
  exact Alg.Asks.step_bind ((Alg.Asks.firstSome fun _ _ => hstop q).bind fun _ _ => Alg.Asks.step_bind Alg.Asks.pure)

private theorem asks_answered_of_stop {stop : ∀ x : FiltQuery, Alg runSig (Option (x.Chain × x.Cert))}
    {P : Stream → Prop} (hstop : ∀ x, (stop x).Asks runLaws.ans P) (q₀ : ℕ) (t : Alg filtSig (List Bool)) :
    (answered stop q₀ t).Asks runLaws.ans P :=
  Alg.Asks.bind (asks_queried_of_stop hstop q₀ t) fun _ _ => Alg.Asks.pure

private theorem asks_twice_of_stop {stop : ∀ x : FiltQuery, Alg runSig (Option (x.Chain × x.Cert))}
    {P : Stream → Prop} (hstop : ∀ x, (stop x).Asks runLaws.ans P) (q₀ : ℕ) (t : Alg filtSig (List Bool)) :
    (twice (answered stop q₀ t)).Asks runLaws.ans P := by
  unfold twice
  refine Alg.Asks.bind (asks_answered_of_stop hstop q₀ t) fun _ _ => ?_
  exact Alg.Asks.bind (asks_answered_of_stop hstop q₀ t) fun _ _ => Alg.Asks.pure

/-- Unitary `Long.Carries` + `events` directly from `Long.Prompt.By` on a `top` context,
for the exact `(code, a) = Timed.exists_told.xdata d` with ZERO payload unfolding. -/
private theorem exists_told_unitary_xby {ι : Type} {L : ι → ℕ} {input : ι → List Crypto.Word}
    {t : ι → Alg runSig (List Bool)} {d}
    (hd : Long.Prompt.By (QL.Machine.top L input) t d)
    (hlists : ∀ i, (t i).Asks runLaws.ans fun J => ∃ l, J.Lists l)
    {l : ℕ} {e : Par} {ps : List ℕ} {x sz N : ℕ}
    (hps : Informed ps (l + x + 2))
    (hL : e.eval (Par.params ps) = l)
    (hT : e.Below (Par.params ps) (l + x + 2))
    (hsz : e.size ≤ sz)
    (hN : timeCoef (textSize (hosted (Timed.exists_told.xdata d).1)) (Timed.exists_told.xdata d).2 sz x *
      timeAt (Timed.exists_told.xdata d).2 l ≤ N) :
    let s : Machine.Source := ⟨(Timed.exists_told.xdata d).1, (Timed.exists_told.xdata d).2, e⟩
    let j := (2 ^ s.a.1 * (l + 2) ^ (s.a.2 + 1) + (3 * textSize (hosted s.code) + 5)).log2 + 1
    ∀ i, L i = l →
      ∃ E : ℕ, (t i).events runAll ≤ E ∧
        QL.Long.Carries (longUnitary s) ps (input i) l E N
          (6 * (2 ^ (j + 1) + 1) * (2 ^ j + l + 1)) (t i) := by
  intro s j i hLi
  have hfits_by := QL.Timed.fits_all.xby _ _ _ _ _ _ hd
  obtain ⟨-, hfeas, ⟨E, ⟨-, hE_ev⟩, hE_pbd⟩, -⟩ := hd
  obtain ⟨B, ⟨-, hB_fits⟩, hB_pbd⟩ := hfits_by
  have hfollows_all := QL.Feas.exists_follows.xby _ _ _ _ _ _ _ _ _ hfeas _
    (QL.PBd.max.xby _ _ _ _ hE_pbd _ hB_pbd)
  obtain ⟨⟨K, hsim, henough⟩, -⟩ := hfollows_all i
  rw [hLi] at hsim henough
  change Sim runLaws.ans s.code (start l (input i)) (t i) K at hsim
  change 2 * (6 + K + (K + 1) * max (E i) (B i)) ≤ roundsAt s.a l at henough
  have hrounds_le : roundsAt s.a l ≤ 2 ^ j := by
    have habove : 2 ^ s.a.1 * (l + 2) ^ (s.a.2 + 1) + (3 * textSize (hosted s.code) + 5) < 2 ^ j :=
      Nat.lt_log2_self
    have hr : roundsAt s.a l ≤ 2 ^ s.a.1 * (l + 2) ^ (s.a.2 + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) s.a.2.le_succ)
    omega
  have hB_le : B i ≤ 2 ^ j := by
    have h1 : max (E i) (B i) ≤ (K + 1) * max (E i) (B i) := Nat.le_mul_of_pos_left _ K.succ_pos
    omega
  have hB_le1 : B i ≤ 2 ^ (j + 1) := hB_le.trans (Nat.pow_le_pow_right two_pos j.le_succ)
  have hB_le2 : B i ≤ 2 ^ (j + 2) := hB_le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have hasks_i : (t i).Asks runLaws.ans (Stream.FitsLists (2 ^ j) (2 ^ (j + 2)) (2 ^ (j + 1))) :=
    ((hB_fits i).and (hlists i)).mono fun J ⟨hfit, hlist⟩ =>
      Stream.FitsLists.of_fits_and_lists (hfit.mono hB_le hB_le2 hB_le1) hlist
  obtain ⟨hpacks, hrounds_lt, hmakes⟩ := makes_par_packed unitaryNoting (hosted s.code) s.a s.level hps hL hT hsz hN
  obtain ⟨-, hwidth, hmid, -⟩ := hpacks.eval
  have hj : 1 ≤ j := Nat.succ_le_succ (Nat.zero_le _)
  have hanc : (unitaryNoting.handler (packed (j + 2) (j + 1) j l)).ancillas =
      6 * (2 ^ (j + 1) + 1) * (2 ^ j + l + 1) := by
    dsimp only [QL.Machine.Device.handler, unitaryNoting, unitaryDevice, QL.Machine.Device.noting, QL.Machine.Device.besides]
    rw [Crypto.Lang.Stmt.ancillas_mapNames, ancillas_unitaryHost, hwidth, hmid]
  have hsil := (hmakes (input i) _ hanc.le).silence
  have habove_txt : 3 * textSize (hosted s.code) + 5 ≤ 2 ^ j := by
    have hlt : 2 ^ s.a.1 * (l + 2) ^ (s.a.2 + 1) + (3 * textSize (hosted s.code) + 5) < 2 ^ j := Nat.lt_log2_self
    omega
  have hobeys := obeys_unitaryProgram (hosted s.code) hj hpacks habove_txt
    (l := input i) (μ := Crypto.Prog.memOf (input i)) fun _ _ => rfl
  have hplays := hsil.plays hobeys
  have hlawful : ∀ J a, runLaws.ans J a → runLaws.ans J a := fun _ _ h => h
  have hfol_i : Machine.Follows runLaws.ans s.code (input i) l (max (E i) (B i)) (roundsAt s.a l) (t i) :=
    ⟨K, hsim, henough⟩
  have hcarries_all : QL.Long.Carries (longUnitary s) ps (input i) l (max (E i) (B i)) N
      (6 * (2 ^ (j + 1) + 1) * (2 ^ j + l + 1)) (t i) :=
    hfol_i.carries QL.Stream.raw_injective hlawful hasks_i (by rw [hmid]; omega) (by rw [hmid]; omega) hplays
  have hev : (t i).events runAll ≤ (max (E i) (B i) : ℕ) :=
    (hE_ev i).trans (Nat.cast_le.2 (le_max_left ..))
  exact ⟨max (E i) (B i), hev, hcarries_all⟩

/-- Unitary analogue of `three_quarters_le` for `longUnitary s`. -/
theorem three_quarters_le_unitary {s : Machine.Source} {ps : List ℕ} {L E N T q m : ℕ}
    {t : Alg runSig (List Bool)} {input : List Crypto.Word} {good : BitVec m → Prop}
    (hev : (twice t).events runAll ≤ E)
    (hcarries : QL.Long.Carries (longUnitary s) ps input L E N q (twice t))
    (hT : N ≤ T) (hm : m ≤ 64 * L)
    (sure : t.Sure runLaws.ans fun l => l = [] ∨ good (word m l))
    (fail : t.prob runLaws (fun l => ¬good (word m l)) ≤ 1 / 2) :
    3 / 4 ≤ outputWeight (longUnitary s) ps T input good := by
  have success := (tsub_le_tsub_left (prob_twice sure fail) 1).trans (hcarries.law hev T m hT hm good)
  have quarter : (1 : ENNReal) - 1 / 2 * (1 / 2) = .ofReal (3 / 4) := by
    rw [show (3 / 4 : ℝ) = 1 - 1 / 2 * (1 / 2) by norm_num, ENNReal.ofReal_sub _ (by norm_num),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_div_of_pos two_pos]
    simp
  rwa [quarter, ENNReal.ofReal_le_ofReal_iff', or_iff_left (by norm_num)] at success

private theorem quasi_le_two_pow (K d c : ℕ) {a r : ℕ} (ha : 1 ≤ a) (hr : r ≤ 8) :
    Machine.quasi K d c (2 ^ a) r ≤ 2 ^ ((K.size + 4 * d + c) * a ^ 2) := by
  have square : a ≤ a ^ 2 := Nat.le_self_pow two_ne_zero a
  have base : 2 ^ a + r + 2 ≤ 2 ^ (4 * a ^ 2) :=
    calc 2 ^ a + r + 2 ≤ 2 ^ (a + 3) := by
          have : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha
          rw [pow_add]
          omega
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
  have factor : K ≤ 2 ^ (K.size * a ^ 2) :=
    K.lt_size_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ (by omega)))
  calc Machine.quasi K d c (2 ^ a) r ≤ 2 ^ (K.size * a ^ 2) * (2 ^ (4 * a ^ 2)) ^ d * 2 ^ (c * a ^ 2) := by
        rw [Machine.quasi, Nat.log2_two_pow]
        gcongr
    _ = _ := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        ring_nf

/-- Unitary `Long.Carries` + `3/4` output bound directly on `QL.Minimal.exists_runsTwice.xdata`
with ZERO payload unfolding! -/
private theorem exists_runsTwice_unitary_xby
    {stop : ∀ x : FiltQuery, Alg runSig (Option (x.Chain × x.Cert))} {d}
    (hs : Certifies.By stop d)
    (hlists : ∀ x, (stop x).Asks runLaws.ans fun J => ∃ l, J.Lists l)
    {Q k₁ k₂ k₃ r₁ r₂ r₃ : ℕ} (hQ : 1 ≤ Q)
    {t₁ t₂ t₃ : ℕ → ℕ → List Bool → Alg filtSig (List Bool)} {d₁ d₂ d₃}
    (h₁ : OracularTold.By Q k₁ t₁ d₁) (h₂ : OracularTold.By Q k₂ t₂ d₂) (h₃ : OracularTold.By Q k₃ t₃ d₃)
    (_first : r₁ < r₂) (_second : r₂ < r₃) (_third : r₃ ≤ 8) :
    let res := @QL.Minimal.exists_runsTwice.xdata d Q k₁ k₂ k₃ r₁ r₂ d₁ d₂ d₃
    let s := res.1
    let c := res.2
    let d_par := 8 * max (max k₁ (max k₂ k₃)) 2 ^ 2
    s.level = Par.level (4 * Q) d_par 1 ∧
    ∀ r, r ≤ 8 → ∀ a, 1 ≤ a →
      let L := Machine.level (4 * Q) d_par 1 (2 ^ a) r
      let N := (timeCoef (textSize (hosted s.code)) s.a
        (8 * ((4 * Q).size + d_par.size + (1 : ℕ).size) + 90) 1 + 1) * timeAt s.a L
      let t_r := if r = r₁ then t₁ else if r = r₂ then t₂ else t₃
      Q * (2 ^ a + 2 ^ a + 2) ^ 2 ≤ L ∧
      N ≤ 2 ^ (c * a ^ 2) ∧
      timeCoef (textSize (hosted s.code)) s.a (8 * ((4 * Q).size + d_par.size + (1 : ℕ).size) + 90) 1 *
        timeAt s.a L ≤ N ∧
      Informed [2 ^ a, r] (L + 1 + 2) ∧
      s.level.eval (Par.params [2 ^ a, r]) = L ∧
      s.level.Below (Par.params [2 ^ a, r]) (L + 1 + 2) ∧
      s.level.size ≤ 8 * ((4 * Q).size + d_par.size + (1 : ℕ).size) + 90 ∧
      ∀ input (m : ℕ) (good : BitVec m → Prop),
        m ≤ 64 * L →
        (t_r a (2 ^ a) (inputBits L input)).Sure filtAns (fun l => good (word m l)) →
        3 / 4 ≤ outputWeight (longUnitary s) [2 ^ a, r] (2 ^ (c * a ^ 2)) input good := by
  intro res s c d_par
  set k := max k₁ (max k₂ k₃)
  have two_le : 2 ≤ d_par :=
    le_trans (by decide) (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (le_max_right k 2) 2))
  let Γ := told ((4 * Q) ^ 2) (2 * d_par) 2 fun n _ => n = 2 ^ n.log2
  have hn := QL.Machine.told_n.xby ((4 * Q) ^ 2) (2 * d_par) 2
    (fun n _ => n = 2 ^ n.log2) (Nat.one_le_pow _ _ (by omega)) (by omega)
  have hr := QL.Machine.told_κ.xby ((4 * Q) ^ 2) (2 * d_par) 2
    (fun n _ => n = 2 ^ n.log2) (Nat.one_le_pow _ _ (by omega)) (by omega)
  have hbits := QL.Machine.told_bits.xby ((4 * Q) ^ 2) (2 * d_par) 2
    (fun n _ => n = 2 ^ n.log2)
  have hmk1 := QL.Poly.mk.xby Γ (fun _ => UnaryNumber) (fun _ => List Bool) _ _
    (fun p => UnaryNumber.mk p.1.1) (fun p => p.1.2.2) _ hn _ hbits
  have hmk2 := QL.Poly.mk.xby Γ (fun _ => UnaryNumber) (fun _ => UnaryNumber × List Bool) _ _
    (fun p => UnaryNumber.mk p.1.1) (fun p => (UnaryNumber.mk p.1.1, p.1.2.2)) _ hn _ hmk1
  have hsz_up : QL.PBd.By Γ (fun p => (toldCtx Q).sz ⟨(p.1.1, p.1.1, p.1.2.2), p.2, p.2 ▸ Nat.one_le_two_pow⟩)
      QL.PBd.sz.xdata := by
    intro p
    refine Nat.lt_of_le_of_lt ?_ (QL.PBd.sz.xby Γ p)
    refine Nat.add_le_add_right (Nat.mul_le_mul_right _ ?_) _
    calc Q ^ 2 * (p.1.1 + p.1.1 + 2) ^ 4 ≤ Q ^ 2 * (2 * (p.1.1 + p.1.2.1 + 2)) ^ 4 := by gcongr; omega
      _ = (4 * Q) ^ 2 * (p.1.1 + p.1.2.1 + 2) ^ 4 := by ring
      _ ≤ _ := by gcongr; omega
  have up_by := QL.Ctx.Le.of_sz.xby (toldCtx Q) Γ
    (fun p => ⟨(p.1.1, p.1.1, p.1.2.2), p.2, p.2 ▸ Nat.one_le_two_pow⟩)
    _ hmk2.2.1 _ hsz_up
  have hquasi_by := QL.Machine.told_quasi.xby ((4 * Q) ^ 2) (2 * d_par) 2 (fun n _ => n = 2 ^ n.log2)
  have hroom_pbd : QL.PBd.By Γ (fun p => (2 ^ p.1.1.log2) ^ (16 * max k 2 ^ 2) * 2 ^ (2 * p.1.1.log2 ^ 2))
      QL.Machine.told_quasi.xdata := by
    intro p
    refine Nat.lt_of_le_of_lt ?_ (hquasi_by p)
    dsimp only
    rw [Machine.quasi, ← p.2, show 16 * max k 2 ^ 2 = 2 * d_par by dsimp only [d_par, k]; ring]
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.le_mul_of_pos_left _ (by positivity)))
  have room_by := QL.Room.of_level.xby Γ (fun p => p.1.1.log2) k _ hroom_pbd
  let t (r a κ x) := if r = r₁ then t₁ a κ x else if r = r₂ then t₂ a κ x else t₃ a κ x
  have hreq1 := QL.Poly.eq.xby Γ (fun _ => ℕ) _ (fun p => p.1.2.1) (fun _ => r₁) (fun _ => inferInstance)
    _ (QL.PolyU.toPoly.xby Γ (fun p => p.1.2.1) _ hr) _ (QL.Poly.const.xby Γ ℕ _ r₁)
  have hreq2 := QL.Poly.eq.xby Γ (fun _ => ℕ) _ (fun p => p.1.2.1) (fun _ => r₂) (fun _ => inferInstance)
    _ (QL.PolyU.toPoly.xby Γ (fun p => p.1.2.1) _ hr) _ (QL.Poly.const.xby Γ ℕ _ r₂)
  have short_by :=
    (priv_xby% QL.Named.MinimalKEM.QL.priv.QL.Minimal.ToldDegree QL Minimal oracular_either xby)
      Γ (fun p => 2 ^ p.1.1.log2) (fun p => 1 + (2 ^ p.1.1.log2).log2) k₁ (max k₂ k₃) k
      (fun p => t₁ p.1.1.log2 p.1.1 p.1.2.2)
      (fun p => if p.1.2.1 = r₂ then t₂ p.1.1.log2 p.1.1 p.1.2.2 else t₃ p.1.1.log2 p.1.1 p.1.2.2)
      (fun p => p.1.2.1 = r₁) inferInstance
      _ hreq1
      _ (QL.Oracular.le.xby _ _ _ _ _ _ _ _ h₁ _ _ _ up_by)
      _ ((priv_xby% QL.Named.MinimalKEM.QL.priv.QL.Minimal.ToldDegree QL Minimal oracular_either xby)
        Γ (fun p => 2 ^ p.1.1.log2) (fun p => 1 + (2 ^ p.1.1.log2).log2) k₂ k₃ (max k₂ k₃)
        (fun p => t₂ p.1.1.log2 p.1.1 p.1.2.2) (fun p => t₃ p.1.1.log2 p.1.1 p.1.2.2)
        (fun p => p.1.2.1 = r₂) inferInstance
        _ hreq2
        _ (QL.Oracular.le.xby _ _ _ _ _ _ _ _ h₂ _ _ _ up_by)
        _ (QL.Oracular.le.xby _ _ _ _ _ _ _ _ h₃ _ _ _ up_by)
        (le_max_left ..) (le_max_right ..))
      (le_max_left ..) (le_max_right ..)
  have prompt_by := QL.Minimal.prompt_twice.xby Γ _ _
    (QL.prompt_answered.xby stop Γ _ _ _
      (QL.Oracular.prompt_queried.xby stop Γ _ _ _ _ _ _ _ short_by _ hs _ room_by))
  have size_le : ∀ n κ, Machine.quasi ((4 * Q) ^ 2) (2 * d_par) 2 n κ ≤ Machine.level (4 * Q) d_par 1 n κ := by
    intro n κ
    calc Machine.quasi ((4 * Q) ^ 2) (2 * d_par) 2 n κ = Machine.quasi (4 * Q) d_par 1 n κ ^ 2 := by
          simp only [Machine.quasi]; ring
      _ ≤ Machine.level (4 * Q) d_par 1 n κ := sq_quasi_le_level ..
  have top_by := QL.Timed.le.xby _ _ _ _ _ _ _ _ prompt_by _ _ _
    (QL.Machine.top_le_told.xby ((4 * Q) ^ 2) (2 * d_par) 2 (4 * Q) d_par 1 (fun n _ => n = 2 ^ n.log2) size_le)
  refine ⟨rfl, fun r hr8 a ha => ?_⟩
  intro L N t_r
  have hroom : Q * (2 ^ a + 2 ^ a + 2) ^ 2 ≤ L := by
    refine le_trans ?_ ((Nat.le_mul_of_pos_right _ (by positivity)).trans (quasi_le_level (4 * Q) d_par 1 (2 ^ a) r))
    calc Q * (2 ^ a + 2 ^ a + 2) ^ 2 ≤ Q * (2 * (2 ^ a + r + 2)) ^ 2 := by gcongr; omega
      _ = 4 * Q * (2 ^ a + r + 2) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hN_le : N ≤ 2 ^ (c * a ^ 2) := by
    have hfast : N ≤ Machine.quasi
        (timeCoef (textSize (hosted s.code)) s.a (8 * ((4 * Q).size + d_par.size + (1 : ℕ).size) + 90) 1 + 1)
        (24 * s.a.1 + ((4 * Q + 2).size + (d_par + 2)) * (2 * (24 * s.a.2 + 24)))
        (1 * (2 * (24 * s.a.2 + 24))) (2 ^ a) r :=
      mul_timeAt_level_le ..
    exact hfast.trans (quasi_le_two_pow _ _ _ ha hr8)
  have htc_le : timeCoef (textSize (hosted s.code)) s.a (8 * ((4 * Q).size + d_par.size + (1 : ℕ).size) + 90) 1 *
      timeAt s.a L ≤ N := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hpair : 2 ^ a + r ≤ L := (add_le_join ..).trans (le_join_right ..)
  have h2a_pos : 1 ≤ 2 ^ a := a.two_pow_pos
  have hinf : Informed [2 ^ a, r] (L + 1 + 2) := ⟨by simp, by simp; omega⟩
  have heval : s.level.eval (Par.params [2 ^ a, r]) = L := Par.eval_level ..
  have hbelow : s.level.Below (Par.params [2 ^ a, r]) (L + 1 + 2) := Par.below_level ..
  have hsize : s.level.size ≤ 8 * ((4 * Q).size + d_par.size + (1 : ℕ).size) + 90 := Par.size_level ..
  refine ⟨hroom, hN_le, htc_le, hinf, heval, hbelow, hsize, fun input m good hm hsure => ?_⟩
  have hlists_top : ∀ p : { x : ℕ × ℕ × List Crypto.Word // x.1 = 2 ^ x.1.log2 },
      (twice (answered stop (1 + (2 ^ p.1.1.log2).log2)
        (t p.1.2.1 p.1.1.log2 p.1.1 (inputBits (Machine.level (4 * Q) d_par 1 p.1.1 p.1.2.1) p.1.2.2)))).Asks
        runLaws.ans fun J => ∃ l, J.Lists l :=
    fun p => asks_twice_of_stop hlists _ _
  have hpower : 2 ^ a = 2 ^ (2 ^ a).log2 := by rw [Nat.log2_two_pow]
  have hunit := exists_told_unitary_xby top_by hlists_top hinf heval hbelow hsize htc_le
    ⟨(2 ^ a, r, input), hpower⟩ rfl
  obtain ⟨E, hev, hcarries⟩ := hunit
  have hlog : (2 ^ a).log2 = a := Nat.log2_two_pow
  have ht_if : (if r = r₁ then t₁ a (2 ^ a) (inputBits L input)
      else if r = r₂ then t₂ a (2 ^ a) (inputBits L input)
      else t₃ a (2 ^ a) (inputBits L input)) = t_r a (2 ^ a) (inputBits L input) := by
    dsimp only [t_r]; split_ifs <;> rfl
  have hask : Asking (t_r a (2 ^ a) (inputBits L input)) (1 + a) := by
    have h := short_by.1.asking ⟨(2 ^ a, r, inputBits L input), hpower⟩
    dsimp only at h
    rw [hlog, ht_if, hlog] at h
    exact h
  obtain ⟨hzero, hfail⟩ := answered_zeroError hs.1 hask (good := fun l => good (word m l)) hsure
  dsimp only at hev hcarries
  rw [hlog, ht_if, hlog] at hev hcarries
  exact three_quarters_le_unitary hev hcarries hN_le hm hzero hfail

/-! ## 3. Concrete Numeral Bounds (`L`, `2 ^ j`, `depth`, `qubits`) — Zero Bignums in Kernel -/

private theorem elim_smallJKeyFinderData_loc
    (P : Machine.Source × ℕ → Prop)
    (h : ∀ (d₀ : _) (d₁ d₂ d₃ : _),
      P (@QL.Minimal.exists_runsTwice.xdata d₀ 25
        (max (2 + 2 + 1) (2 * 5 - 1)) (max (3 + 3 + 1) (2 * 5 - 1)) (max (4 + 4 + 1) (2 * 11 - 1))
        2 3 d₁ d₂ d₃)) :
    P smallJKeyFinderData := by
  unfold smallJKeyFinderData QL.Named.MLKEMSmallJ.QL.MLKEMn256.mlkem3329_smallJ_exists_data.xdata
  exact h _ _ _ _

/-- 0ms definitional identity for `smallJKeyFinderData.1.level`. -/
theorem smallJKeyFinderData_level_eq :
    smallJKeyFinderData.1.level = Par.level 100 3528 1 := by
  refine elim_smallJKeyFinderData_loc (fun res => res.1.level = Par.level 100 3528 1) fun d₀ d₁ d₂ d₃ => ?_
  have hKd : ((4 * 25 : ℕ), 8 * max (max (max (2 + 2 + 1) (2 * 5 - 1))
      (max (max (3 + 3 + 1) (2 * 5 - 1)) (max (4 + 4 + 1) (2 * 11 - 1)))) 2 ^ 2) = (100, 3528) := by
    decide
  change Par.level (4 * 25) _ 1 = Par.level 100 3528 1
  exact congrArg (fun p : ℕ × ℕ => Par.level p.1 p.2 1) hKd

private theorem exists_conducts_two_exponent_eq_loc (K d c : ℕ)
    (P : (((BinaryTree × (Pol × Pol × Pol)) × Pol) × (Pol × Pol × Pol)) × (Pol × Pol × Pol)) :
    let q := @QL.Named.End.QL.Machine.exists_conducts_two.xdata K d c P
    q.K.size + 4 * q.d + q.c =
      (timeCoef (textSize (QL.Machine.hosted (QuasiProg.source q).code)) (QuasiProg.source q).a
        (8 * (K.size + d.size + c.size) + 90) c + 1).size +
      4 * (24 * (QuasiProg.source q).a.1 + ((K + 2).size + (d + 2)) * (2 * (24 * (QuasiProg.source q).a.2 + 24))) +
      c * (2 * (24 * (QuasiProg.source q).a.2 + 24)) := rfl

private def expFormula_loc (K d : ℕ) (res : Machine.Source × ℕ) : Prop :=
  res.2 =
    (timeCoef (textSize (QL.Machine.hosted res.1.code)) res.1.a
      (8 * (K.size + d.size + (1 : ℕ).size) + 90) 1 + 1).size +
    4 * (24 * res.1.a.1 + ((K + 2).size + (d + 2)) * (2 * (24 * res.1.a.2 + 24))) +
    1 * (2 * (24 * res.1.a.2 + 24))

private theorem after_eq_snd_loc {α β : Type} (x : α × β) : QL.Named.after x = x.2 := rfl

/-- 0ms definitional identity for `smallJKeyFinderExponent`. -/
private theorem smallJKeyFinderExponent_eq_formula :
    (timeCoef (textSize (hosted smallJKeyFinderData.1.code)) smallJKeyFinderData.1.a 250 1 + 1).size +
      4 * (24 * smallJKeyFinderData.1.a.1 +
        ((100 + 2).size + (3528 + 2)) * (2 * (24 * smallJKeyFinderData.1.a.2 + 24))) +
      1 * (2 * (24 * smallJKeyFinderData.1.a.2 + 24)) = smallJKeyFinderExponent := by
  have hexp : expFormula_loc 100 3528 smallJKeyFinderData := by
    refine elim_smallJKeyFinderData_loc (expFormula_loc 100 3528) fun d₀ d₁ d₂ d₃ => ?_
    have h : expFormula_loc (4 * 25)
        (8 * max (max (max (2 + 2 + 1) (2 * 5 - 1))
          (max (max (3 + 3 + 1) (2 * 5 - 1)) (max (4 + 4 + 1) (2 * 11 - 1)))) 2 ^ 2)
        (@QL.Minimal.exists_runsTwice.xdata d₀ 25
          (max (2 + 2 + 1) (2 * 5 - 1)) (max (3 + 3 + 1) (2 * 5 - 1)) (max (4 + 4 + 1) (2 * 11 - 1))
          2 3 d₁ d₂ d₃) := by
      unfold expFormula_loc
      dsimp only [QL.Minimal.exists_runsTwice.xdata, QL.Named.keep]
      exact exists_conducts_two_exponent_eq_loc _ _ _ _
    have hKd : ((4 * 25 : ℕ), 8 * max (max (max (2 + 2 + 1) (2 * 5 - 1))
        (max (max (3 + 3 + 1) (2 * 5 - 1)) (max (4 + 4 + 1) (2 * 11 - 1)))) 2 ^ 2) = (100, 3528) := by
      decide
    exact (congrArg (fun p : ℕ × ℕ => expFormula_loc p.1 p.2 _) hKd).mp h
  unfold expFormula_loc at hexp
  have hs250 : 8 * ((100 : ℕ).size + (3528 : ℕ).size + (1 : ℕ).size) + 90 = 250 := by decide
  rw [hs250] at hexp
  change _ = QL.Named.after smallJKeyFinderData
  rw [after_eq_snd_loc]
  exact hexp.symm

private theorem level_add_two_le_sym {r k1 k2 p e : ℕ}
    (hK : (100 + 2 : ℕ) ^ 2 ≤ 2 ^ k1) (hbase : 256 + r + 2 ≤ 2 ^ k2)
    (hp : (3528 + 2) * 2 = p)
    (hexp : k1 + k2 * p + 128 = e) :
    Machine.level 100 3528 1 256 r + 2 ≤ 2 ^ e := by
  have h1 := Machine.level_pow_le (K := 100) (d := 3528) (c := 1) (e := 1) 256 r
  simp only [pow_one, mul_one, Machine.quasi] at h1
  have hlog : (256 : ℕ).log2 = 8 := by decide
  rw [hlog, hp] at h1
  have h2 : 2 ^ (2 * 8 ^ 2) = 2 ^ 128 := by decide
  rw [h2] at h1
  have hpow : (256 + r + 2) ^ p ≤ (2 ^ k2) ^ p := Nat.pow_le_pow_left hbase p
  calc Machine.level 100 3528 1 256 r + 2
      ≤ (100 + 2) ^ 2 * (256 + r + 2) ^ p * 2 ^ 128 := h1
    _ ≤ 2 ^ k1 * (2 ^ k2) ^ p * 2 ^ 128 := by gcongr
    _ = 2 ^ e := by rw [← pow_mul, ← pow_add, ← pow_add, hexp]

/-- Clean `2 ^ 63682` upper bound on `Machine.level 100 3528 1 256 r + 2` for `r ≤ 4`. -/
theorem smallJ_level_add_two_le {r : ℕ} (hr : r ≤ 4) :
    Machine.level 100 3528 1 256 r + 2 ≤ 2 ^ 63682 :=
  level_add_two_le_sym (k1 := 14) (k2 := 9) (p := 7060) (by decide) (by omega) (by decide) (by decide)

/-! ### Purely Symbolic Power-of-Two Bridge Lemmas (Zero Large-Literal Evaluation!) -/

private theorem three_mul_add_five_le {x : ℕ} (hx : 1 ≤ x) : 3 * x + 5 ≤ x * 2 ^ 3 := by omega

private theorem two_pow_j_le_sym {a1 a2 ts L D k1 k2 kL pL kd : ℕ}
    (ha1 : a1 ≤ 2 ^ k1) (ha2 : a2 ≤ 2 ^ k2) (hL : L + 2 ≤ 2 ^ kL)
    (hts : ts ≤ (2 ^ D + 1) * (2 * (D + 2) + 4))
    (hD : 2 * (D + 2) + 4 ≤ 2 ^ 48)
    (hD_pow : D + 52 ≤ 2 ^ 47)
    (h47 : 47 ≤ k1)
    (hL_pow : kL ≤ pL)
    (hpL : pL ≤ 2 ^ 16)
    (hk2_shift : k2 + 17 ≤ kd) :
    let j := (2 ^ a1 * (L + 2) ^ (a2 + 1) + (3 * ts + 5)).log2 + 1
    2 ^ j ≤ 2 ^ (2 ^ k1 + 2 ^ kd + 2) := by
  intro j
  have ha2' : a2 + 1 ≤ 2 ^ (k2 + 1) := by
    rw [pow_succ]; have := k2.two_pow_pos; omega
  have hL' : L + 2 ≤ 2 ^ pL := hL.trans (Nat.pow_le_pow_right two_pos hL_pow)
  have hpowL : (L + 2) ^ (a2 + 1) ≤ 2 ^ (2 ^ kd) := by
    have h1 : (L + 2) ^ (a2 + 1) ≤ 2 ^ (pL * (a2 + 1)) :=
      (Nat.pow_le_pow_left hL' _).trans_eq (pow_mul 2 _ _).symm
    have h2 : pL * (a2 + 1) ≤ 2 ^ kd := by
      calc pL * (a2 + 1) ≤ 2 ^ 16 * 2 ^ (k2 + 1) := Nat.mul_le_mul hpL ha2'
        _ = 2 ^ (k2 + 17) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ kd := Nat.pow_le_pow_right two_pos hk2_shift
    exact h1.trans (Nat.pow_le_pow_right two_pos h2)
  have hX : 2 ^ a1 * (L + 2) ^ (a2 + 1) ≤ 2 ^ (2 ^ k1 + 2 ^ kd) :=
    (Nat.mul_le_mul (Nat.pow_le_pow_right two_pos ha1) hpowL).trans_eq (pow_add 2 _ _).symm
  have hts_le : 3 * ts + 5 ≤ 2 ^ (D + 52) := by
    have hD1 : 2 ^ D + 1 ≤ 2 ^ (D + 1) := by
      rw [pow_succ, Nat.mul_two]; exact Nat.add_le_add_left D.two_pow_pos _
    have hts1 : ts ≤ 2 ^ (D + 49) :=
      hts.trans ((Nat.mul_le_mul hD1 hD).trans_eq (by rw [← pow_add]))
    have h3 : 3 * 2 ^ (D + 49) + 5 ≤ 2 ^ (D + 52) :=
      (three_mul_add_five_le (D + 49).two_pow_pos).trans_eq
        ((pow_add 2 (D + 49) 3).symm.trans (congrArg (2 ^ ·) (Nat.add_assoc D 49 3)))
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hts1) 5).trans h3
  have htxt : 3 * ts + 5 ≤ 2 ^ (2 ^ k1 + 2 ^ kd) :=
    hts_le.trans (Nat.pow_le_pow_right two_pos
      (hD_pow.trans ((Nat.pow_le_pow_right two_pos h47).trans (Nat.le_add_right _ _))))
  set M := 2 ^ a1 * (L + 2) ^ (a2 + 1) + (3 * ts + 5)
  have hMpos : M ≠ 0 := Nat.ne_of_gt (Nat.add_pos_right _ (Nat.succ_pos _))
  have h2j : 2 ^ j ≤ 2 * M := by
    have hlog := Nat.log2_self_le hMpos
    change 2 ^ (M.log2 + 1) ≤ 2 * M
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 hlog
  have hsum : 2 * (2 ^ (2 ^ k1 + 2 ^ kd) + 2 ^ (2 ^ k1 + 2 ^ kd)) = 2 ^ (2 ^ k1 + 2 ^ kd + 2) := by
    rw [pow_add]; ring
  exact h2j.trans ((Nat.mul_le_mul_left 2 (Nat.add_le_add hX htxt)).trans_eq hsum)

private theorem depth_le_sym {a1 a2 ts L D k1 k2 kL pL kd kc : ℕ}
    (ha1 : a1 ≤ 2 ^ k1) (ha2 : a2 ≤ 2 ^ k2) (hL : L + 2 ≤ 2 ^ kL)
    (hts : ts ≤ (2 ^ D + 1) * (2 * (D + 2) + 4))
    (hD : 2 * (D + 2) + 4 ≤ 2 ^ 48)
    (hD_pow : D + 52 ≤ 2 ^ 47)
    (h47 : 47 ≤ k1)
    (hL_pow : kL ≤ pL)
    (hpL : pL ≤ 2 ^ 16)
    (hk2_shift : k2 + 17 ≤ kd)
    (hd2 : 2 ≤ kd) (hdk : kd + 1 ≤ k1) (hkc : k1 + 1 = kc) :
    let j := (2 ^ a1 * (L + 2) ^ (a2 + 1) + (3 * ts + 5)).log2 + 1
    2 ^ (j + 2) ≤ 2 ^ (2 ^ kc) := by
  intro j
  have hj := two_pow_j_le_sym ha1 ha2 hL hts hD hD_pow h47 hL_pow hpL hk2_shift
  have hexp : 2 ^ k1 + 2 ^ kd + 4 ≤ 2 ^ kc := by
    have ha : 4 ≤ 2 ^ kd := (show 4 = 2 ^ 2 by decide) ▸ Nat.pow_le_pow_right two_pos hd2
    have hb : 2 * 2 ^ kd ≤ 2 ^ k1 := by rw [← pow_succ']; exact Nat.pow_le_pow_right two_pos hdk
    subst hkc; rw [pow_succ]; omega
  calc 2 ^ (j + 2) = 2 ^ j * 2 ^ 2 := pow_add 2 j 2
    _ ≤ 2 ^ (2 ^ k1 + 2 ^ kd + 2) * 2 ^ 2 := Nat.mul_le_mul_right _ hj
    _ = 2 ^ (2 ^ k1 + 2 ^ kd + 4) := by rw [← pow_add, Nat.add_assoc]
    _ ≤ 2 ^ (2 ^ kc) := Nat.pow_le_pow_right two_pos hexp

private theorem qubits_le_sym {a1 a2 ts L D k1 k2 kL pL kd kc : ℕ}
    (ha1 : a1 ≤ 2 ^ k1) (ha2 : a2 ≤ 2 ^ k2) (hL : L + 2 ≤ 2 ^ kL)
    (hts : ts ≤ (2 ^ D + 1) * (2 * (D + 2) + 4))
    (hD : 2 * (D + 2) + 4 ≤ 2 ^ 48)
    (hD_pow : D + 52 ≤ 2 ^ 47)
    (h47 : 47 ≤ k1)
    (hL_pow : kL ≤ pL)
    (hpL : pL ≤ 2 ^ 16)
    (hk2_shift : k2 + 17 ≤ kd)
    (hd3 : 3 ≤ kd) (hdk : kd + 2 ≤ k1) (hkc : k1 + 2 = kc) :
    let j := (2 ^ a1 * (L + 2) ^ (a2 + 1) + (3 * ts + 5)).log2 + 1
    6 * (2 ^ (j + 1) + 1) * (2 ^ j + L + 1) ≤ 2 ^ (2 ^ kc) := by
  intro j
  have hj := two_pow_j_le_sym ha1 ha2 hL hts hD hD_pow h47 hL_pow hpL hk2_shift
  have habove : 2 ^ a1 * (L + 2) ^ (a2 + 1) + (3 * ts + 5) < 2 ^ j := Nat.lt_log2_self
  have hL_le : L + 1 ≤ 2 ^ j := by
    have h1 : L + 2 ≤ 2 ^ a1 * (L + 2) ^ (a2 + 1) :=
      (Nat.le_self_pow a2.succ_ne_zero _).trans (Nat.le_mul_of_pos_left _ a1.two_pow_pos)
    omega
  have hj1 : 1 ≤ 2 ^ j := j.two_pow_pos
  have hquad : 6 * (2 ^ (j + 1) + 1) * (2 ^ j + L + 1) ≤ 2 ^ 6 * (2 ^ j) ^ 2 := by
    have hf1 : 2 ^ (j + 1) + 1 ≤ 3 * 2 ^ j := by rw [pow_succ]; omega
    have hf2 : 2 ^ j + L + 1 ≤ 2 * 2 ^ j := by omega
    calc 6 * (2 ^ (j + 1) + 1) * (2 ^ j + L + 1)
        ≤ 6 * (3 * 2 ^ j) * (2 * 2 ^ j) := by gcongr
      _ = 36 * (2 ^ j) ^ 2 := by ring
      _ ≤ 2 ^ 6 * (2 ^ j) ^ 2 := Nat.mul_le_mul_right _ (by decide)
  have hexp : 6 + 2 * (2 ^ k1 + 2 ^ kd + 2) ≤ 2 ^ kc := by
    have ha : 10 ≤ 2 ^ (kd + 1) :=
      (show 10 ≤ 2 ^ 4 by decide).trans (Nat.pow_le_pow_right two_pos (by omega))
    have hb : 2 * 2 ^ (kd + 1) ≤ 2 ^ (k1 + 1) := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right two_pos (by omega)
    have hc : 2 * 2 ^ kd = 2 ^ (kd + 1) := (pow_succ' 2 kd).symm
    have hd : 2 * 2 ^ k1 = 2 ^ (k1 + 1) := (pow_succ' 2 k1).symm
    subst hkc
    rw [show k1 + 2 = (k1 + 1) + 1 by omega, pow_succ]
    omega
  calc 6 * (2 ^ (j + 1) + 1) * (2 ^ j + L + 1)
      ≤ 2 ^ 6 * (2 ^ j) ^ 2 := hquad
    _ ≤ 2 ^ 6 * (2 ^ (2 ^ k1 + 2 ^ kd + 2)) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj 2)
    _ = 2 ^ (6 + 2 * (2 ^ k1 + 2 ^ kd + 2)) := by rw [← pow_mul, mul_comm _ 2, ← pow_add]
    _ ≤ 2 ^ (2 ^ kc) := Nat.pow_le_pow_right two_pos hexp

/-- Concrete finite coherent gate depth upper bound: `2 ^ (j + 2) ≤ 2 ^ (2 ^ 7050)`. -/
theorem smallJ_depth_le_concrete {r : ℕ} (hr : r ≤ 4) :
    let s := smallJKeyFinderData.1
    let L := Machine.level 100 3528 1 256 r
    let j := (2 ^ s.a.1 * (L + 2) ^ (s.a.2 + 1) + (3 * textSize (hosted s.code) + 5)).log2 + 1
    2 ^ (j + 2) ≤ 2 ^ (2 ^ 7050) :=
  depth_le_sym (pL := 65536) (kd := 4017)
    smallJKeyFinderData_a1_le
    smallJKeyFinderData_a2_le
    (smallJ_level_add_two_le hr)
    (textSize_le_of_depth_le smallJKeyFinderData_code_depth_le)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Concrete sharp qubit upper bound: `6 * (2 ^ (j + 1) + 1) * (2 ^ j + L + 1) ≤ 2 ^ (2 ^ 7051)`. -/
theorem smallJ_qubits_le_concrete {r : ℕ} (hr : r ≤ 4) :
    let s := smallJKeyFinderData.1
    let L := Machine.level 100 3528 1 256 r
    let j := (2 ^ s.a.1 * (L + 2) ^ (s.a.2 + 1) + (3 * textSize (hosted s.code) + 5)).log2 + 1
    6 * (2 ^ (j + 1) + 1) * (2 ^ j + L + 1) ≤ 2 ^ (2 ^ 7051) :=
  qubits_le_sym (pL := 65536) (kd := 4017)
    smallJKeyFinderData_a1_le
    smallJKeyFinderData_a2_le
    (smallJ_level_add_two_le hr)
    (textSize_le_of_depth_le smallJKeyFinderData_code_depth_le)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ## 4. Main Theorems: Sharp Qubits on `smallJKeyFinder` & All-5-Field Finite Depth on `smallJUnitaryKeyFinder` -/

private theorem enat_le_of_nat_le {a b : ℕ} (h : a ≤ b) : (a : ℕ∞) ≤ (b : ℕ∞) :=
  Nat.cast_le.mpr h

/-- **Upgrade 1 — Sharp Concrete Qubits on `smallJKeyFinder`**:
Certifies `qubits := 2 ^ (2 ^ 7051)` (`= T ^ (1 / 2048)`) directly on the original
`smallJKeyFinder` (`smallJKeyFinderData.1.long.withCoin`), alongside `time = space = 2 ^ (2 ^ 7062)`
and `queries := 0`, across all three FIPS 203 ML-KEM sets at `n = 256, q = 3329`. -/
theorem smallJKeyFinder_uses_and_solves_concrete_qubits :
    ∀ p ∈ parameterSets,
      let T : ℕ := 2 ^ (2 ^ 7062)
      let Q : ℕ := 2 ^ (2 ^ 7051)
      smallJKeyFinder.Uses (keyRecovery p 256 3329).ar.withCoin [256, p.rank]
        { time := T, qubits := Q, space := T, queries := 0 } Option.isSome ∧
      smallJKeyFinder.SolvesAllInstancesButFraction (keyRecovery p 256 3329)
        (told := [256, p.rank]) (time := T)
        (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) := by
  intro p hp
  obtain ⟨huses, hsolves⟩ := smallJKeyFinder_uses_and_solves_concrete p hp
  have hr4 : p.rank ≤ 4 := by
    simp only [parameterSets, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  have hr8 : p.rank ≤ 8 := by omega
  set s := smallJKeyFinderData.1
  set L := Machine.level 100 3528 1 256 p.rank
  have hlev := smallJKeyFinderData_level_eq
  have hpair : 256 + p.rank ≤ L := (add_le_join ..).trans (le_join_right ..)
  have hinf : Informed [256, p.rank] (L + 1 + 2) := ⟨by simp, by simp; omega⟩
  have heval : s.level.eval (Par.params [256, p.rank]) = L := by rw [hlev]; exact Par.eval_level ..
  have hbelow : s.level.Below (Par.params [256, p.rank]) (L + 1 + 2) := by rw [hlev]; exact Par.below_level ..
  have hsize : s.level.size ≤ 250 := by
    rw [hlev]
    exact (Par.size_level ..).trans (by decide)
  have hN : timeCoef (textSize (hosted s.code)) s.a 250 1 * timeAt s.a L ≤ 2 ^ (2 ^ 7062) := by
    have hmul : timeCoef (textSize (hosted s.code)) s.a 250 1 * timeAt s.a L ≤
        (timeCoef (textSize (hosted s.code)) s.a 250 1 + 1) * timeAt s.a L :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hquasi := mul_timeAt_level_le (timeCoef (textSize (hosted s.code)) s.a 250 1 + 1) 100 3528 1 256 p.rank s.a
    have hq2 := quasi_le_two_pow
      (timeCoef (textSize (hosted s.code)) s.a 250 1 + 1)
      (24 * s.a.1 + ((100 + 2).size + (3528 + 2)) * (2 * (24 * s.a.2 + 24)))
      (1 * (2 * (24 * s.a.2 + 24))) (a := 8) (by decide) hr8
    rw [show (2 : ℕ) ^ 8 = 256 by decide] at hq2
    dsimp only [s] at hq2
    rw [smallJKeyFinderExponent_eq_formula] at hq2
    exact (hmul.trans (hquasi.trans hq2)).trans smallJKeyFinder_time_le_concrete
  have hq_exact := long_qubitsWithin_exact s hinf heval hbelow hsize hN
  have hq_conc : smallJKeyFinder.QubitsWithin (keyRecovery p 256 3329).ar.withCoin [256, p.rank]
      ((2 ^ (2 ^ 7051) : ℕ) : ℕ∞) := by
    intro O R l fuel r hr
    exact le_trans (hq_exact O R l fuel r hr) (enat_le_of_nat_le (smallJ_qubits_le_concrete hr4))
  exact ⟨Prog.Uses.intro huses.time hq_conc huses.space huses.queries huses.depth, hsolves⟩

/-- The closed, explicit, choice-free, measurement-free episodic `Minimal.QuantumProgram`
compiled from `smallJKeyFinderData.1` via `longUnitary`. -/
def smallJUnitaryKeyFinder : QuantumProgram := (longUnitary smallJKeyFinderData.1).withCoin

private lemma pow_83_100_256_le' : (83 / 100 : ℝ) ^ (2 ^ 8) ≤ 1 / 400 := by
  have h4 : (83 / 100 : ℝ) ^ 4 ≤ 48 / 100 := by norm_num
  have h16 : (83 / 100 : ℝ) ^ 16 ≤ 6 / 100 := by
    rw [show (16 : ℕ) = 4 * 4 by decide, pow_mul]
    calc ((83 / 100 : ℝ) ^ 4) ^ 4 ≤ (48 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) h4 4
      _ ≤ 6 / 100 := by norm_num
  have h32 : (83 / 100 : ℝ) ^ 32 ≤ 4 / 1000 := by
    rw [show (32 : ℕ) = 16 * 2 by decide, pow_mul]
    calc ((83 / 100 : ℝ) ^ 16) ^ 2 ≤ (6 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h16 2
      _ ≤ 4 / 1000 := by norm_num
  have h64 : (83 / 100 : ℝ) ^ 64 ≤ 1 / 400 := by
    rw [show (64 : ℕ) = 32 * 2 by decide, pow_mul]
    calc ((83 / 100 : ℝ) ^ 32) ^ 2 ≤ (4 / 1000 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h32 2
      _ ≤ 1 / 400 := by norm_num
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)).trans h64

private lemma pow_half_256_le' : (1 / 2 : ℝ) ^ (2 ^ 8) ≤ 1 / 400 :=
  (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide : 9 ≤ 2 ^ 8)).trans (by norm_num)

private lemma two_rpow_neg_four_eq' : (2 : ℝ) ^ (-(256 : ℝ) / 2 ^ 6) = 1 / 16 := by
  have hexp : -(256 : ℝ) / 2 ^ 6 = (-4 : ℤ) := by norm_num
  rw [hexp, Real.rpow_intCast]; norm_num

private lemma ballSq512_le_of_normW_le' {n : ℕ} [NeZero n] (hn : n = 256) {s e : Fin 2 → Negacyclic ℤ n}
    (hshort : normW 1 s e ≤ √1785) :
    5 * ballSq512 (s, e) ≤ 9 * (4 * (n : ℤ)) := by
  subst hn
  have hsq : normW 1 s e ^ 2 ≤ 1785 := by
    calc normW 1 s e ^ 2 ≤ (√1785) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hshort 2
      _ = 1785 := Real.sq_sqrt (by norm_num)
  have hball : ((ballSq512 (s, e) : ℤ) : ℝ) = normW 1 s e ^ 2 := by
    rw [normW_sq, Fintype.sum_prod_type, Fintype.sum_sum_type]
    unfold ballSq512; push_cast; simp [weight, coef, KEM.rows]
  have hle_int : ballSq512 (s, e) ≤ 1785 := by
    exact_mod_cast (show ((ballSq512 (s, e) : ℤ) : ℝ) ≤ (1785 : ℤ) by rw [hball]; exact_mod_cast hsq)
  omega

private lemma int_abs_lt_two_pow' {x : ℤ} {B k : ℕ} (hx : |x| ≤ B) (hB : B < 3329)
    (h3329 : 3329 < 2 ^ k) : |x| < 2 ^ k :=
  hx.trans_lt (by exact_mod_cast hB.trans h3329)

private lemma forAllButFraction_of_real_le' {Ω : Type} [MeasurableSpace Ω] [Fintype Ω]
    [MeasurableSingletonClass Ω] [Nonempty Ω] {P : Ω → Prop} {ε : ℝ}
    (h : (unif Ω).real {ω | ¬P ω} ≤ ε) :
    Minimal.ForAllButFraction ε P := by
  have hreal : (unif Ω).real {x | ¬P x} =
      ((Nat.card {x // ¬P x} : ℕ) : ℝ) / (Fintype.card Ω : ℝ) := by
    rw [unif, measureReal_def, ProbabilityTheory.uniformOn,
      ProbabilityTheory.cond_apply MeasurableSet.univ, Set.univ_inter,
      Measure.count_apply_finite _ (Set.toFinite _),
      Measure.count_apply_finite _ (Set.toFinite _)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Nat.card_eq_fintype_card, Fintype.card_subtype, div_eq_inv_mul]
    congr 1
    · congr 2; simp
    · congr 1; congr 1; ext x; simp
  rw [hreal] at h
  unfold Minimal.ForAllButFraction
  exact (div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos)).1 h

private theorem uses_five_of_three {P : Prog Empty Empty} {ps : List ℕ} {T Q D : ℕ}
    (htime : P.withCoin.Within Arity.empty.withCoin ps 0 T)
    (hqubits : P.withCoin.QubitsWithin Arity.empty.withCoin ps Q)
    (hdepth : P.withCoin.DepthWithin Arity.empty.withCoin ps 0 (D : ℕ)) :
    P.withCoin.Uses Arity.empty.withCoin ps
      { time := T, qubits := Q, space := T, depth := D, queries := 0 } Option.isSome := by
  refine ⟨hqubits, fun O R input res hres => ?_⟩
  obtain ⟨hhalt, hcost⟩ := htime O R input trivial res hres
  have hspace : (res.space : ℕ∞) ≤ (T : ℕ∞) :=
    Nat.cast_le.2 ((Crypto.Prog.space_le_cost _ _ _ _ _ res hres).trans hcost)
  have hdep : res.depth ≤ (D : ℕ∞) := hdepth T O R input trivial res hres hhalt
  have hzero : (∑ o : Crypto.Adjoin Empty ⊕ Empty with
        Option.isSome (o.elim id Crypto.Arity.empty.withCoin.emb), res.calls o) = 0 := by
    refine Finset.sum_eq_zero fun o ho => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
    rcases o with (⟨⟩ | ⟨⟨⟩⟩) | ⟨⟨⟩⟩; simp at ho
  exact ⟨hhalt, hcost, hspace, hdep, by simp [hzero]⟩

/-- Abstract ML-KEM-512/768/1024 correctness & 5-field `Uses` assembly for `(longUnitary s).withCoin`.
Keeping `(s : Machine.Source)` and `(c T Q D : ℕ)` opaque ensures zero unfolding of the extracted
DAG or large power-of-two literals during elaboration. -/
private theorem unitaryKeyFinder_uses_and_solves_abstract
    (res res' : Machine.Source × ℕ) (hres : res' = res) (K_par d_par T Q D : ℕ)
    (hK : K_par = 100) (hd_par : d_par = 3528)
    (hT : 2 ^ (res.2 * 8 ^ 2) ≤ T)
    (hQ : ∀ r ≤ 4,
      let L := Machine.level 100 3528 1 256 r
      let j := (2 ^ res.1.a.1 * (L + 2) ^ (res.1.a.2 + 1) + (3 * textSize (hosted res.1.code) + 5)).log2 + 1
      6 * (2 ^ (j + 1) + 1) * (2 ^ j + L + 1) ≤ Q)
    (hD : ∀ r ≤ 4,
      let L := Machine.level 100 3528 1 256 r
      let j := (2 ^ res.1.a.1 * (L + 2) ^ (res.1.a.2 + 1) + (3 * textSize (hosted res.1.code) + 5)).log2 + 1
      2 ^ (j + 2) ≤ D)
    (hruns : ∀ r ≤ 8, ∀ a, 1 ≤ a →
      let L := Machine.level K_par d_par 1 (2 ^ a) r
      let N := (timeCoef (textSize (hosted res'.1.code)) res'.1.a
        (8 * (K_par.size + d_par.size + (1 : ℕ).size) + 90) 1 + 1) * timeAt res'.1.a L
      let t_r := if r = 2 then withoutFirstRow smallJKeyText512
        else if r = 3 then withoutFirstRow smallJKeyText768 else withoutFirstRow smallJKeyText1024
      25 * (2 ^ a + 2 ^ a + 2) ^ 2 ≤ L ∧
      N ≤ 2 ^ (res'.2 * a ^ 2) ∧
      timeCoef (textSize (hosted res'.1.code)) res'.1.a (8 * (K_par.size + d_par.size + (1 : ℕ).size) + 90) 1 *
        timeAt res'.1.a L ≤ N ∧
      Informed [2 ^ a, r] (L + 1 + 2) ∧
      res'.1.level.eval (Par.params [2 ^ a, r]) = L ∧
      res'.1.level.Below (Par.params [2 ^ a, r]) (L + 1 + 2) ∧
      res'.1.level.size ≤ 8 * (K_par.size + d_par.size + (1 : ℕ).size) + 90 ∧
      ∀ input (m : ℕ) (good : BitVec m → Prop),
        m ≤ 64 * L →
        (t_r a (2 ^ a) (inputBits L input)).Sure filtAns (fun l => good (word m l)) →
        3 / 4 ≤ outputWeight (longUnitary res'.1) [2 ^ a, r] (2 ^ (res'.2 * a ^ 2)) input good) :
    ∀ p ∈ parameterSets,
      (longUnitary res.1).withCoin.Uses (keyRecovery p 256 3329).ar.withCoin [256, p.rank]
        { time := T, qubits := Q, space := T, depth := D, queries := 0 } Option.isSome ∧
      QuantumProgram.SolvesAllInstancesButFraction (longUnitary res.1).withCoin (keyRecovery p 256 3329)
        (told := [256, p.rank]) (time := T)
        (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) := by
  subst hres; subst hK; subst hd_par
  obtain ⟨s, c⟩ := res'
  have : NeZero 3329 := ⟨by decide⟩
  have hhigh : ∀ (n : ℕ), n = 256 → 3329 ≤ 2 ^ n := fun n hn => by
    subst hn; exact (by decide : 3329 ≤ 2 ^ 12).trans (Nat.pow_le_pow_right (by decide) (by decide))
  have hq2 : 2 ≤ 3329 := by decide
  have hbridge : ∀ (a : ℕ) (ha : a = 8) (p : ParameterSet)
      (B : ℕ) (hB : B < 3329) (key : KeyCoins p (2 ^ a) 3329) (kwords : ℕ)
      (input : 2 ^ a * (1 + p.rank * p.rank * 2 ^ a + p.rank * 2 ^ a) ≤ kwords)
      (t : ℕ → ℕ → List Bool → Alg filtSig (List Bool))
      (f : ∀ q : ℕ, Matrix (Fin p.rank) (Fin p.rank) (NegacyclicMod (2 ^ a) q) →
        (Fin p.rank → NegacyclicMod (2 ^ a) q) → Alg filtSig (List Bool))
      (ht : t a (2 ^ a) = MLWE.onInstance a (2 ^ a) p.rank p.rank f)
      (hf : (f 3329 (matrixOf key.A)
          (MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e))).Sure filtAns fun l =>
          l = MLWE.keyBits (2 ^ a) (MLWE.rowsOf (polys key.s, polys key.e)) ++ [true])
      (hsec : CoefLe B (KEM.rows (polys key.s)))
      (herr : CoefLe B (KEM.rows (polys key.e))),
      (withoutFirstRow t a (2 ^ a)
        (inputBits kwords key.instanceWord.words)).Sure filtAns fun l =>
          ∀ i j, read (2 ^ a) (word _ l) i j = key.s i j := by
    intro a ha p B hB key kwords input t f ht hf hsec herr
    have hhi : 3329 ≤ 2 ^ (2 ^ a) := hhigh (2 ^ a) (by subst ha; rfl)
    have fits : QL.Minimal.Fits (2 ^ a) 3329 := QL.Minimal.fits_of_le NeZero.one_le hhi
    rintro _ ⟨l, out, rfl⟩ i j
    have hsure :
        (t a (2 ^ a) (inputBits kwords key.instanceWord.words)).Sure filtAns
          fun l' =>
            MatrixInMemory.mat (κ := 2 ^ a) (r := p.rank) (c := 2 ^ a)
              (word _ (l'.drop (64 * (2 ^ a) * (2 ^ a)))) = .of key.s := by
      rw [ht, onInstance_words key.instanceWord input (key.mat_modulus hhi) hq2,
        key.matOfRows_instanceWord hhi, key.modQ_t hhi]
      refine hf.mono ?_
      rintro _ rfl
      have hdrop := mat_drop_keyBits (d := p.rank) (m := p.rank) (n := 2 ^ a) (κ := 2 ^ a)
        (x := MLWE.rowsOf (polys key.s, polys key.e)) fits.pos
        (fun i j => int_abs_lt_two_pow' (hsec i j) hB fits.lt)
        fun i j => int_abs_lt_two_pow' (herr i j) hB fits.lt
      exact hdrop.trans (congrArg Matrix.of (KEM.rows_polys key.s))
    rw [read_eq, hsure l out, Matrix.of_apply]
  suffices hgen : ∀ (a : ℕ) (ha : a = 8),
      ∀ p ∈ parameterSets,
        (longUnitary s).withCoin.Uses (keyRecovery p (2 ^ a) 3329).ar.withCoin [2 ^ a, p.rank]
          { time := T, qubits := Q, space := T, depth := D, queries := 0 } Option.isSome ∧
        QuantumProgram.SolvesAllInstancesButFraction (longUnitary s).withCoin (keyRecovery p (2 ^ a) 3329)
          (told := [2 ^ a, p.rank]) (time := T)
          (fraction := 2 ^ (-((2 ^ a : ℕ) : ℝ) / 2 ^ 6)) by
    exact hgen 8 rfl
  intro a ha p hp
  have h1a : 1 ≤ a := by omega
  have h2a_eq : 2 ^ a = 256 := by subst ha; rfl
  have hr4 : p.rank ≤ 4 := by
    simp only [parameterSets, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  have hr8 : p.rank ≤ 8 := by omega
  obtain ⟨hroom, hN_le, htc_le, hinf, heval, hbelow, hsize, hout⟩ := hruns p.rank hr8 a h1a
  have hT_le : 2 ^ (c * a ^ 2) ≤ T := by subst ha; exact hT
  have hN_conc : (timeCoef (textSize (hosted s.code)) s.a
      (8 * ((100 : ℕ).size + (3528 : ℕ).size + (1 : ℕ).size) + 90) 1 + 1) *
      timeAt s.a (Machine.level 100 3528 1 (2 ^ a) p.rank) ≤ T :=
    hN_le.trans hT_le
  have huses : (longUnitary s).withCoin.Uses (keyRecovery p (2 ^ a) 3329).ar.withCoin [2 ^ a, p.rank]
      { time := T, qubits := Q, space := T, depth := D, queries := 0 } Option.isSome := by
    obtain ⟨hw, hq, hd⟩ := longUnitary_within_qubits_depth s
      hinf heval hbelow hsize (htc_le.trans hN_conc)
    have hq' : (longUnitary s).withCoin.QubitsWithin Arity.empty.withCoin [2 ^ a, p.rank] Q := by
      intro O R l fuel r hr
      refine le_trans (hq O R l fuel r hr) (enat_le_of_nat_le ?_)
      rw [h2a_eq]; exact hQ p.rank hr4
    have hd' : (longUnitary s).withCoin.DepthWithin Arity.empty.withCoin [2 ^ a, p.rank] 0 (D : ℕ) := by
      intro fuel O R l _ r hr hhalt
      refine le_trans (hd fuel O R l trivial r hr hhalt) (enat_le_of_nat_le ?_)
      rw [h2a_eq]; exact hD p.rank hr4
    exact uses_five_of_three hw hq' hd'
  refine ⟨huses, ?_⟩
  have htime_c : (longUnitary s).withCoin.Within Arity.empty.withCoin [2 ^ a, p.rank] 0 (2 ^ (c * a ^ 2)) :=
    (longUnitary_within_qubits_depth s hinf heval hbelow hsize (htc_le.trans hN_le)).1
  have hprob_eq : ∀ key : KeyCoins p (2 ^ a) 3329,
      (keyRecovery p (2 ^ a) 3329).successProb (longUnitary s).withCoin [2 ^ a, p.rank] T key =
      (keyRecovery p (2 ^ a) 3329).successProb (longUnitary s).withCoin [2 ^ a, p.rank] (2 ^ (c * a ^ 2)) key := by
    intro key
    rw [Problem.successProb_eq, Problem.successProb_eq,
      htime_c.timed_eq trivial hT_le, htime_c.timed_eq trivial le_rfl]
  simp only [QuantumProgram.SolvesAllInstancesButFraction, hprob_eq]
  have hfrac : (2 : ℝ) ^ (-((2 ^ a : ℕ) : ℝ) / 2 ^ 6) = 1 / 16 := by
    rw [h2a_eq]; exact two_rpow_neg_four_eq'
  rw [hfrac]
  simp only [parameterSets, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · -- ML-KEM-512 (`r = 2`, `J = 5, R = 1785`)
    have hroom_512 : (2 + 1) ^ 2 * (2 ^ a + 2 ^ a + 2) ^ 2 ≤ Machine.level 100 3528 1 (2 ^ a) 2 :=
      (Nat.mul_le_mul_right _ (by decide : (2 + 1) ^ 2 ≤ 25)).trans hroom
    obtain ⟨input, output⟩ := room_le (D := 2) (m := 2) (R := 2) (n := 2 ^ a) (κ := 2 ^ a)
      (le_of_eq_of_le (by ring) hroom_512)
    have hdraws := draws_keyCoins (p := ⟨2, 3, 2, 10, 4⟩) (n := 2 ^ a) (q := 3329)
    have hdec_prob : (unif (KeyCoins ⟨2, 3, 2, 10, 4⟩ (2 ^ a) 3329)).real
        {ω | ¬Decodable 1 (1311 / 1000) (√1785) (matrixOf ω.A) (polys ω.s) (polys ω.e)} ≤ 3 / 50 := by
      subst ha; exact mlkem512_3329_J5_prob_le_three_fiftieths hdraws
    have huniq_prob := prob_not_uniqueAtBall_512 (a := a) (q := 3329) (by omega) (by rw [h2a_eq]; decide) hdraws
      (fun key => by rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _)
      (fun key => by rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _)
    have h83 : (83 / 100 : ℝ) ^ (2 ^ a) ≤ 1 / 400 := by subst ha; exact pow_83_100_256_le'
    refine forAllButFraction_of_real_le' ?_
    have hsub : {key : KeyCoins ⟨2, 3, 2, 10, 4⟩ (2 ^ a) 3329 |
        ¬(2 / 3 ≤ (keyRecovery ⟨2, 3, 2, 10, 4⟩ (2 ^ a) 3329).successProb
          (longUnitary s).withCoin [2 ^ a, 2] (2 ^ (c * a ^ 2)) key)} ⊆
        {key | ¬Decodable 1 (1311 / 1000) (√1785) (matrixOf key.A) (polys key.s) (polys key.e)} ∪
        {key | ¬UniqueAtBall512 (matrixOf key.A) (polys key.s) (polys key.e)} := by
      intro key hbad
      by_contra hmem
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hmem
      obtain ⟨hdec, huniq⟩ := hmem
      apply hbad
      rw [successProb_winScore (longUnitary s) _ _ key
        (win := fun key y => ∀ i j, read (2 ^ a) y i j = key.s i j)]
      refine le_trans (by norm_num) (hout key.instanceWord.words _ _ output ?_)
      simp only [ite_true]
      have secret : CoefLe 3 (KEM.rows (polys key.s)) := by
        rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _
      have error : CoefLe 3 (KEM.rows (polys key.e)) := by
        rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _
      have hmin : ENNReal.ofReal (decodingRatio 5 * √1785) <
          extendedMinNormalizedDet (latA 1 (matrixOf key.A)) :=
        lt_of_le_of_lt (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right decodingRatio_5_lt.le (Real.sqrt_nonneg _))) hdec.1
      have hsols : (MLWE.solutions (matrixOf key.A)
          (MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e)) 1 5 1785).Sure filtAns fun y =>
            ∃ l, y = .inl l ∧ (polys key.s, polys key.e) ∈ l ∧
              ∀ p ∈ l, MLWE.IsSolution (matrixOf key.A)
                (MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e)) p.1 p.2 := by
        refine (MLWE.solutions_list (a := a) (q := 3329) (ω := 1) (ωsq := 1) (ϱ := √1785)
          (J := 5) (R := 1785) one_ne_zero (by simp) (by positivity) (by simp) (by decide) hmin).mono ?_
        rintro _ ⟨l, rfl, hlist, -⟩
        exact ⟨l, rfl, (hlist.mem (polys key.s, polys key.e)).2 ⟨rfl, hdec.2⟩,
          fun p hp => ((hlist.mem p).1 hp).1⟩
      have hball : 5 * ballSq512 (polys key.s, polys key.e) ≤ 9 * (4 * ((2 ^ a : ℕ) : ℤ)) :=
        ballSq512_le_of_normW_le' h2a_eq hdec.2
      exact hbridge a ha ⟨2, 3, 2, 10, 4⟩ 3 (by decide) key _ input smallJKeyText512
        (fun q A u => smallJPick (2 ≤ q) A u 5 1785 (ballOk512 (2 ^ a))
          (fun p => MLWE.keyBits (2 ^ a) (MLWE.rowsOf p)))
        rfl
        ((smallJPick_complete hq2 hsols ⟨secret, error, hball⟩).mono fun _ ⟨⟨s, e⟩, solves, hok, hl⟩ => by
          obtain ⟨rfl, rfl⟩ := huniq s e solves hok; exact hl)
        secret error
    have : IsProbabilityMeasure (unif (KeyCoins ⟨2, 3, 2, 10, 4⟩ (2 ^ a) 3329)) :=
      isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
    have hunion := (measureReal_mono (μ := unif (KeyCoins ⟨2, 3, 2, 10, 4⟩ (2 ^ a) 3329)) hsub).trans
      (measureReal_union_le _ _)
    linarith [hunion, hdec_prob, huniq_prob, h83]
  · -- ML-KEM-768 (`r = 3`, `J = 5, R = 1775`)
    have hroom_768 : (3 + 1) ^ 2 * (2 ^ a + 2 ^ a + 2) ^ 2 ≤ Machine.level 100 3528 1 (2 ^ a) 3 :=
      (Nat.mul_le_mul_right _ (by decide : (3 + 1) ^ 2 ≤ 25)).trans hroom
    obtain ⟨input, output⟩ := room_le (D := 3) (m := 3) (R := 3) (n := 2 ^ a) (κ := 2 ^ a)
      (le_of_eq_of_le (by ring) hroom_768)
    have hdraws := draws_keyCoins (p := ⟨3, 2, 2, 10, 4⟩) (n := 2 ^ a) (q := 3329)
    have hdec_prob : (unif (KeyCoins ⟨3, 2, 2, 10, 4⟩ (2 ^ a) 3329)).real
        {ω | ¬Decodable 1 (1311 / 1000) (√1775) (matrixOf ω.A) (polys ω.s) (polys ω.e)} ≤ 3 / 50 := by
      subst ha; exact mlkem768_3329_J5_prob_le_three_fiftieths hdraws
    have huniq_prob := prob_not_uniqueAt_768 (a := a) (q := 3329) (by omega) (by rw [h2a_eq]; decide) hdraws
      (fun key => by rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _)
      (fun key => by rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _)
    have hhalf : (1 / 2 : ℝ) ^ (2 ^ a) ≤ 1 / 400 := by subst ha; exact pow_half_256_le'
    refine forAllButFraction_of_real_le' ?_
    have hsub : {key : KeyCoins ⟨3, 2, 2, 10, 4⟩ (2 ^ a) 3329 |
        ¬(2 / 3 ≤ (keyRecovery ⟨3, 2, 2, 10, 4⟩ (2 ^ a) 3329).successProb
          (longUnitary s).withCoin [2 ^ a, 3] (2 ^ (c * a ^ 2)) key)} ⊆
        {key | ¬Decodable 1 (1311 / 1000) (√1775) (matrixOf key.A) (polys key.s) (polys key.e)} ∪
        {key | ¬UniqueAt 2 2 (matrixOf key.A) (polys key.s) (polys key.e)} := by
      intro key hbad
      by_contra hmem
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hmem
      obtain ⟨hdec, huniq⟩ := hmem
      apply hbad
      rw [successProb_winScore (longUnitary s) _ _ key
        (win := fun key y => ∀ i j, read (2 ^ a) y i j = key.s i j)]
      refine le_trans (by norm_num) (hout key.instanceWord.words _ _ output ?_)
      simp only [show (3 : ℕ) ≠ 2 by decide, ite_false, ite_true]
      have secret : CoefLe 2 (KEM.rows (polys key.s)) := by
        rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _
      have error : CoefLe 2 (KEM.rows (polys key.e)) := by
        rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _
      have hmin : ENNReal.ofReal (decodingRatio 5 * √1775) <
          extendedMinNormalizedDet (latA 1 (matrixOf key.A)) :=
        lt_of_le_of_lt (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right decodingRatio_5_lt.le (Real.sqrt_nonneg _))) hdec.1
      have hsols : (MLWE.solutions (matrixOf key.A)
          (MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e)) 1 5 1775).Sure filtAns fun y =>
            ∃ l, y = .inl l ∧ (polys key.s, polys key.e) ∈ l ∧
              ∀ p ∈ l, MLWE.IsSolution (matrixOf key.A)
                (MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e)) p.1 p.2 := by
        refine (MLWE.solutions_list (a := a) (q := 3329) (ω := 1) (ωsq := 1) (ϱ := √1775)
          (J := 5) (R := 1775) one_ne_zero (by simp) (by positivity) (by simp) (by decide) hmin).mono ?_
        rintro _ ⟨l, rfl, hlist, -⟩
        exact ⟨l, rfl, (hlist.mem (polys key.s, polys key.e)).2 ⟨rfl, hdec.2⟩,
          fun p hp => ((hlist.mem p).1 hp).1⟩
      exact hbridge a ha ⟨3, 2, 2, 10, 4⟩ 2 (by decide) key _ input smallJKeyText768
        (fun q A u => smallJPick (2 ≤ q) A u 5 1775
          (fun p => KEM.CoefLe 2 (KEM.rows p.1) ∧ KEM.CoefLe 2 (KEM.rows p.2))
          (fun p => MLWE.keyBits (2 ^ a) (MLWE.rowsOf p)))
        rfl
        ((smallJPick_complete hq2 hsols ⟨secret, error⟩).mono fun _ ⟨⟨s, e⟩, solves, ⟨hs, he⟩, hl⟩ => by
          obtain ⟨rfl, rfl⟩ := huniq s e solves hs he; exact hl)
        secret error
    have : IsProbabilityMeasure (unif (KeyCoins ⟨3, 2, 2, 10, 4⟩ (2 ^ a) 3329)) :=
      isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
    have hunion := (measureReal_mono (μ := unif (KeyCoins ⟨3, 2, 2, 10, 4⟩ (2 ^ a) 3329)) hsub).trans
      (measureReal_union_le _ _)
    linarith [hunion, hdec_prob, huniq_prob, hhalf]
  · -- ML-KEM-1024 (`r = 4`, `J = 11, R = 2215`)
    obtain ⟨input, output⟩ := room_le (D := 4) (m := 4) (R := 4) (n := 2 ^ a) (κ := 2 ^ a)
      (le_of_eq_of_le (by ring) hroom)
    have hdraws := draws_keyCoins (p := ⟨4, 2, 2, 11, 5⟩) (n := 2 ^ a) (q := 3329)
    have hdec_prob : (unif (KeyCoins ⟨4, 2, 2, 11, 5⟩ (2 ^ a) 3329)).real
        {ω | ¬Decodable 1 (1170 / 1000) (√2215) (matrixOf ω.A) (polys ω.s) (polys ω.e)} ≤ 3 / 50 := by
      subst ha; exact mlkem1024_3329_J11_prob_le_three_fiftieths hdraws
    have huniq_prob := prob_not_uniqueAt_1024 (a := a) (q := 3329) (by omega) (by rw [h2a_eq]; decide) hdraws
      (fun key => by rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _)
      (fun key => by rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _)
    have hhalf : (1 / 2 : ℝ) ^ (2 ^ a) ≤ 1 / 400 := by subst ha; exact pow_half_256_le'
    refine forAllButFraction_of_real_le' ?_
    have hsub : {key : KeyCoins ⟨4, 2, 2, 11, 5⟩ (2 ^ a) 3329 |
        ¬(2 / 3 ≤ (keyRecovery ⟨4, 2, 2, 11, 5⟩ (2 ^ a) 3329).successProb
          (longUnitary s).withCoin [2 ^ a, 4] (2 ^ (c * a ^ 2)) key)} ⊆
        {key | ¬Decodable 1 (1170 / 1000) (√2215) (matrixOf key.A) (polys key.s) (polys key.e)} ∪
        {key | ¬UniqueAt 2 2 (matrixOf key.A) (polys key.s) (polys key.e)} := by
      intro key hbad
      by_contra hmem
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hmem
      obtain ⟨hdec, huniq⟩ := hmem
      apply hbad
      rw [successProb_winScore (longUnitary s) _ _ key
        (win := fun key y => ∀ i j, read (2 ^ a) y i j = key.s i j)]
      refine le_trans (by norm_num) (hout key.instanceWord.words _ _ output ?_)
      simp only [show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, ite_false]
      have secret : CoefLe 2 (KEM.rows (polys key.s)) := by
        rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _
      have error : CoefLe 2 (KEM.rows (polys key.e)) := by
        rw [KEM.rows_polys]; exact fun _ _ => abs_centeredBinomial_le _
      have hmin : ENNReal.ofReal (decodingRatio 11 * √2215) <
          extendedMinNormalizedDet (latA 1 (matrixOf key.A)) :=
        lt_of_le_of_lt (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right decodingRatio_11_lt.le (Real.sqrt_nonneg _))) hdec.1
      have hsols : (MLWE.solutions (matrixOf key.A)
          (MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e)) 1 11 2215).Sure filtAns fun y =>
            ∃ l, y = .inl l ∧ (polys key.s, polys key.e) ∈ l ∧
              ∀ p ∈ l, MLWE.IsSolution (matrixOf key.A)
                (MLWE.sample (matrixOf key.A) (polys key.s) (polys key.e)) p.1 p.2 := by
        refine (MLWE.solutions_list (a := a) (q := 3329) (ω := 1) (ωsq := 1) (ϱ := √2215)
          (J := 11) (R := 2215) one_ne_zero (by simp) (by positivity) (by simp) (by decide) hmin).mono ?_
        rintro _ ⟨l, rfl, hlist, -⟩
        exact ⟨l, rfl, (hlist.mem (polys key.s, polys key.e)).2 ⟨rfl, hdec.2⟩,
          fun p hp => ((hlist.mem p).1 hp).1⟩
      exact hbridge a ha ⟨4, 2, 2, 11, 5⟩ 2 (by decide) key _ input smallJKeyText1024
        (fun q A u => smallJPick (2 ≤ q) A u 11 2215
          (fun p => KEM.CoefLe 2 (KEM.rows p.1) ∧ KEM.CoefLe 2 (KEM.rows p.2))
          (fun p => MLWE.keyBits (2 ^ a) (MLWE.rowsOf p)))
        rfl
        ((smallJPick_complete hq2 hsols ⟨secret, error⟩).mono fun _ ⟨⟨s, e⟩, solves, ⟨hs, he⟩, hl⟩ => by
          obtain ⟨rfl, rfl⟩ := huniq s e solves hs he; exact hl)
        secret error
    have : IsProbabilityMeasure (unif (KeyCoins ⟨4, 2, 2, 11, 5⟩ (2 ^ a) 3329)) :=
      isProbabilityMeasure_uniformOn (Set.toFinite _) Set.univ_nonempty
    have hunion := (measureReal_mono (μ := unif (KeyCoins ⟨4, 2, 2, 11, 5⟩ (2 ^ a) 3329)) hsub).trans
      (measureReal_union_le _ _)
    linarith [hunion, hdec_prob, huniq_prob, hhalf]

private theorem pow_mul_le_of_eq {a b T : ℕ} (heq : a = b) (h : 2 ^ (a * 8 ^ 2) ≤ T) :
    2 ^ (b * 8 ^ 2) ≤ T := heq ▸ h

private theorem smallJKeyFinderExponent_eq_snd : smallJKeyFinderExponent = smallJKeyFinderData.2 := by
  unfold smallJKeyFinderExponent
  exact after_eq_snd_loc smallJKeyFinderData

/-- **Upgrade 2 — All-Five-Field Concrete Finite Resource Certificate Including Coherent Gate Depth**:
For the closed, explicit, unconditional `Minimal.QuantumProgram` `smallJUnitaryKeyFinder`
(`(longUnitary smallJKeyFinderData.1).withCoin`), across all three NIST FIPS 203 parameter sets
(`ML-KEM-512`, `ML-KEM-768`, `ML-KEM-1024`) at literal `n = 256, q = 3329`:
- `time   := 2 ^ (2 ^ 7062)`
- `qubits := 2 ^ (2 ^ 7051)` (`T ^ (1 / 2048)`)
- `space  := 2 ^ (2 ^ 7062)`
- `depth  := 2 ^ (2 ^ 7050)` (**strictly finite coherent gate depth**, `T ^ (1 / 4096)`!)
- `queries := 0`
AND `SolvesAllInstancesButFraction` (`fraction = 2 ^ (-(256 : ℝ) / 2 ^ 6) = 1/16`, `successProb ≥ 2/3`). -/
theorem smallJUnitaryKeyFinder_uses_and_solves_concrete :
    ∀ p ∈ parameterSets,
      let T : ℕ := 2 ^ (2 ^ 7062)
      let Q : ℕ := 2 ^ (2 ^ 7051)
      let D : ℕ := 2 ^ (2 ^ 7050)
      smallJUnitaryKeyFinder.Uses (keyRecovery p 256 3329).ar.withCoin [256, p.rank]
        { time := T, qubits := Q, space := T, depth := D, queries := 0 } Option.isSome ∧
      smallJUnitaryKeyFinder.SolvesAllInstancesButFraction (keyRecovery p 256 3329)
        (told := [256, p.rank]) (time := T)
        (fraction := 2 ^ (-(256 : ℝ) / 2 ^ 6)) := by
  unfold smallJUnitaryKeyFinder
  obtain ⟨stop, hcert, hlists⟩ := exists_budgeted_lists_by
  have pos : 1 ≤ 25 := by decide
  have h1_by := QL.OracularTold.withoutFirstRow.xby 25 _ pos _ _
    ((priv_xby% QL.Named.MLKEMSmallJ.QL.priv.QL.MLKEMn256.MLKEMSmallJEndToEnd QL MLKEMn256 oracular_smallJKeyText512 xby)
      25 pos)
  have h2_by := QL.OracularTold.withoutFirstRow.xby 25 _ pos _ _
    ((priv_xby% QL.Named.MLKEMSmallJ.QL.priv.QL.MLKEMn256.MLKEMSmallJEndToEnd QL MLKEMn256 oracular_smallJKeyText768 xby)
      25 pos)
  have h3_by := QL.OracularTold.withoutFirstRow.xby 25 _ pos _ _
    ((priv_xby% QL.Named.MLKEMSmallJ.QL.priv.QL.MLKEMn256.MLKEMSmallJEndToEnd QL MLKEMn256 oracular_smallJKeyText1024 xby)
      25 pos)
  obtain ⟨-, hruns⟩ := exists_runsTwice_unitary_xby hcert hlists pos h1_by h2_by h3_by
    (r₁ := 2) (r₂ := 3) (r₃ := 4) (by decide) (by decide) (by decide)
  have hdata_eq : @QL.Named.MinimalKEM.QL.Minimal.exists_runsTwice.xdata QL.Named.Stop.QL.exists_budgeted.xdata 25
      (max (2 + 2 + 1) (2 * 5 - 1)) (max (3 + 3 + 1) (2 * 5 - 1)) (max (4 + 4 + 1) (2 * 11 - 1))
      2 3
      (QL.Named.MinimalKEM.QL.OracularTold.withoutFirstRow.xdata
        (priv_xby% QL.Named.MLKEMSmallJ.QL.priv.QL.MLKEMn256.MLKEMSmallJEndToEnd QL MLKEMn256 oracular_smallJKeyText512 xdata))
      (QL.Named.MinimalKEM.QL.OracularTold.withoutFirstRow.xdata
        (priv_xby% QL.Named.MLKEMSmallJ.QL.priv.QL.MLKEMn256.MLKEMSmallJEndToEnd QL MLKEMn256 oracular_smallJKeyText768 xdata))
      (QL.Named.MinimalKEM.QL.OracularTold.withoutFirstRow.xdata
        (priv_xby% QL.Named.MLKEMSmallJ.QL.priv.QL.MLKEMn256.MLKEMSmallJEndToEnd QL MLKEMn256 oracular_smallJKeyText1024 xdata)) =
      smallJKeyFinderData := by
    unfold smallJKeyFinderData QL.Named.MLKEMSmallJ.QL.MLKEMn256.mlkem3329_smallJ_exists_data.xdata
    rfl
  exact unitaryKeyFinder_uses_and_solves_abstract
    smallJKeyFinderData _ hdata_eq
    (4 * 25)
    (8 * max (max (max (2 + 2 + 1) (2 * 5 - 1))
      (max (max (3 + 3 + 1) (2 * 5 - 1)) (max (4 + 4 + 1) (2 * 11 - 1)))) 2 ^ 2)
    (2 ^ (2 ^ 7062)) (2 ^ (2 ^ 7051)) (2 ^ (2 ^ 7050))
    (by decide) (by decide)
    (pow_mul_le_of_eq smallJKeyFinderExponent_eq_snd smallJKeyFinder_time_le_concrete)
    (fun r hr => smallJ_qubits_le_concrete hr)
    (fun r hr => smallJ_depth_le_concrete hr)
    hruns

end QL.MLKEMn256
