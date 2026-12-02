/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import QL.MLKEMn256.BasisPoolAndP01Reuse
import Mathlib.Tactic

/-!
# End-to-End Central-Series `Preparation.Near` Tower Plugged into `P01`'s `Stab.find_output`

Builds the concrete `Staged` central conversion tower (`centralStep`, `centralTower`), proves
exact `Preparation.Near` propagation with **zero** step error at every central layer, proves
exact `Preparation.Repeats` counts, and plugs the tower directly into `P01`'s `QL.Stab.find_output`
to obtain whole-algorithm generator recovery (`FindsGenerators`).
-/

@[expose] public section

namespace QL.MLKEMn256

open QL QL.Stab QL.F2 Finset

section CentralTower

variable {Γ : Type} [Group Γ] {n : ℕ} (e : Γ ≃ V n)

/-- One concrete central-layer `Staged` conversion step (`central := true, d := 1`, zero step error). -/
noncomputable def centralStep {μ : ℕ} (φ : V μ → Γ) (P : Preparation (V n)) : Preparation (V n) :=
  P.node (μ + 1) (conversion (e 1) true 1 (fun z => e (φ z)) (Strings.of e).regular)

/-- **`Preparation.Near` for One Central Conversion Step (Zero Step Error)**:
Directly invokes `Preparation.Near.convert` with `central := true, d := 1` (`stepError true 1 = 0`). -/
theorem centralStep_near {μ : ℕ} {A A' K : Subgroup Γ} {φ : V μ → Γ}
    (layer : IsLayer A A' φ) (hK : A' ≤ K) (hc : Central A A')
    {P : Preparation (V n)} {δ : ℝ} (hP : P.Near (regular e) K δ) :
    (centralStep e φ P).Near (regular e) (K ⊔ A) ((μ + 1 : ℕ) * δ) := by
  have h := Preparation.Near.convert (Action.Is.regular e) hP (central := true) (d := 1)
    (le_refl 1) layer hK (fun _ => ⟨hc, rfl⟩)
  simpa [centralStep, stepError] using h

/-- Exact `Repeats` count for one central conversion step: multiplies `start` copies by `μ + 1`. -/
theorem centralStep_repeats {μ h : ℕ} (φ : V μ → Γ) {start P : Preparation (V n)}
    (hP : P.Repeats start h) :
    (centralStep e φ P).Repeats start ((μ + 1) * h) :=
  hP.node (V := conversion (e 1) true 1 (fun z => e (φ z)) (Strings.of e).regular)
    (fun _ => count_conversion (fun _ => count_regular ..) ..)

/-- Product of branching widths `(μ k + 1)` from `k = j + 1` up to `ℓ - 1` (number of `start`
copies used to prepare level `j`, hiding `H ⊔ S (j + 1)`). -/
def towerWidth (μ : ℕ → ℕ) (ℓ : ℕ) : ℕ → ℕ
  | 0 => 1
  | h + 1 => (μ (ℓ - 1 - h) + 1) * towerWidth μ ℓ h

/-- Concrete `ℓ`-level central conversion tower built by iterating `centralStep` `h` times
from `start` (where `h = 0` is `start`, hiding `H ⊔ S ℓ = H`). -/
noncomputable def centralTowerAux (ℓ : ℕ) {μ : ℕ → ℕ} (φ : ∀ j, V (μ j) → Γ)
    (start : Preparation (V n)) : ℕ → Preparation (V n)
  | 0 => start
  | h + 1 => centralStep e (φ (ℓ - 1 - h)) (centralTowerAux ℓ φ start h)

/-- Level-`j` preparation circuit (`0 ≤ j < ℓ`), hiding `H ⊔ S (j + 1)`. -/
noncomputable def centralTower (ℓ : ℕ) {μ : ℕ → ℕ} (φ : ∀ j, V (μ j) → Γ)
    (start : Preparation (V n)) (j : ℕ) : Preparation (V n) :=
  centralTowerAux e ℓ φ start (ℓ - 1 - j)

/-- **`Preparation.Near` at Every Height `h < ℓ` of `centralTowerAux` (Zero Step Error)**:
Inductive proof along any central series `IsSeries ℓ μ S φ`. -/
theorem centralTowerAux_near {ℓ : ℕ} {μ : ℕ → ℕ} {S : ℕ → Subgroup Γ} {φ : ∀ j, V (μ j) → Γ}
    (hS : IsSeries ℓ μ S φ) (hC : ∀ j < ℓ, Central (S j) (S (j + 1)))
    {H : Subgroup Γ} {start : Preparation (V n)} {δ₀ : ℝ}
    (hstart : start.Near (regular e) H δ₀) :
    ∀ h < ℓ, (centralTowerAux e ℓ φ start h).Near (regular e) (H ⊔ S (ℓ - h))
      ((towerWidth μ ℓ h : ℕ) * δ₀) := by
  intro h
  induction h with
  | zero =>
    intro _
    simpa [centralTowerAux, towerWidth, hS.bot] using hstart
  | succ h ih =>
    intro hh
    have ih' := ih (by omega)
    have hidx : ℓ - 1 - h < ℓ := by omega
    have hstep := centralStep_near e (hS.layer (ℓ - 1 - h) hidx)
      (by
        have heq : ℓ - 1 - h + 1 = ℓ - h := by omega
        rw [heq]; exact le_sup_right)
      (hC (ℓ - 1 - h) hidx) ih'
    have hsup : H ⊔ S (ℓ - h) ⊔ S (ℓ - 1 - h) = H ⊔ S (ℓ - (h + 1)) := by
      have h1 : ℓ - 1 - h = ℓ - (h + 1) := by omega
      have h2 : S (ℓ - h) ≤ S (ℓ - (h + 1)) := by
        have hle := (hS.layer (ℓ - 1 - h) hidx).le
        have heq1 : ℓ - 1 - h + 1 = ℓ - h := by omega
        rw [heq1, h1] at hle
        exact hle
      rw [h1, sup_assoc, sup_eq_right.mpr h2]
    rw [hsup] at hstep
    simpa [centralTowerAux, towerWidth, Nat.cast_mul, mul_assoc] using hstep

/-- **Whole-Algorithm Generator Recovery Plugged Directly Into `P01`'s `Stab.find_output`**:
For any `ℓ`-step central series `IsSeries ℓ μ S φ` and any initial preparation `start`
satisfying `start.Near (regular e) H δ₀`, the full `ℓ`-level sieve driven by `centralTower`
recovers a generating set of `H` of size `≤ muBelow μ ℓ` with failure probability at most
`1 / 16 + muBar ℓ μ * ∑ l < ℓ, (1 + muBelow μ l) * (towerWidth μ ℓ (ℓ - 1 - l) * δ₀)`. -/
theorem centralTower_finds_generators {ℓ : ℕ} {μ : ℕ → ℕ} {S : ℕ → Subgroup Γ}
    {φ : ∀ j, V (μ j) → Γ} (hS : IsSeries ℓ μ S φ) (hC : ∀ j < ℓ, Central (S j) (S (j + 1)))
    {H : Subgroup Γ} {start : Preparation (V n)} {δ₀ : ℝ}
    (hstart : start.Near (regular e) H δ₀) :
    ∃ K, ((Strings.of e).find ℓ (fun j z => e (φ j z)) (centralTower e ℓ φ start)).HasLaw K ∧
      FindsGenerators e K H (muBelow μ ℓ)
        (1 / 16 + muBar ℓ μ * ∑ l ∈ Finset.range ℓ,
          (1 + muBelow μ l) * ((towerWidth μ ℓ (ℓ - 1 - l) : ℕ) * δ₀)) := by
  refine p01_sieve_descent_generic e hS ?_
  intro j hj
  have h := centralTowerAux_near e hS hC hstart (ℓ - 1 - j) (by omega)
  have heq : ℓ - (ℓ - 1 - j) = j + 1 := by omega
  simpa [centralTower, heq] using h

/-- Whole-tower `Repeats` for `centralTowerAux`: height `h` uses exactly `towerWidth μ ℓ h` copies of `start`. -/
theorem centralTowerAux_repeats (ℓ : ℕ) {μ : ℕ → ℕ} (φ : ∀ j, V (μ j) → Γ)
    (start : Preparation (V n)) :
    ∀ h, (centralTowerAux e ℓ φ start h).Repeats start (towerWidth μ ℓ h)
  | 0 => Preparation.Repeats.refl
  | h + 1 => centralStep_repeats e (φ (ℓ - 1 - h)) (centralTowerAux_repeats ℓ φ start h)

/-- Whole-tower `Repeats` for `centralTower`: level `j` uses exactly `towerWidth μ ℓ (ℓ - 1 - j)` copies of `start`. -/
theorem centralTower_repeats (ℓ : ℕ) {μ : ℕ → ℕ} (φ : ∀ j, V (μ j) → Γ)
    (start : Preparation (V n)) (j : ℕ) :
    (centralTower e ℓ φ start j).Repeats start (towerWidth μ ℓ (ℓ - 1 - j)) :=
  centralTowerAux_repeats e ℓ φ start (ℓ - 1 - j)

/-- Exact total `start` copy count for the full `ℓ`-level `find` circuit driven by `centralTower`,
via `P01`'s `Strings.copies_find`. -/
theorem centralTower_find_copies (ℓ : ℕ) {μ : ℕ → ℕ} (φ : ∀ j, V (μ j) → Γ)
    {start : Preparation (V n)} {a : ℕ} (once : start.circuit.Applies a 1 1) :
    let copies : ℕ := ∑ l ∈ Finset.range ℓ, muBar ℓ μ * (1 + muBelow μ l) * towerWidth μ ℓ (ℓ - 1 - l)
    ((Strings.of e).find ℓ (fun j z => e (φ j z)) (centralTower e ℓ φ start)).circuit.Applies a copies copies :=
  (Strings.of e).copies_find (fun j z => e (φ j z)) (centralTower_repeats e ℓ φ start) once

/-! ## Amortized-Pool Step & Whole-Tower `Repeats` / `Near` / `find_output` (e.g. `w ≈ 346` vs `689`) -/

/-- Product of amortized per-level branching factors `w k` across `h` conversion steps. -/
def amortizedWidth (w : ℕ → ℕ) (ℓ : ℕ) : ℕ → ℕ
  | 0 => 1
  | h + 1 => w (ℓ - 1 - h) * amortizedWidth w ℓ h

/-- Generic `ℓ`-level tower built from any per-level step family `step : ℕ → Preparation (V n) → Preparation (V n)`
(for example, an amortized basis-pool conversion step consuming `w j ≈ 346` copies instead of `μ j + 1 = 689`). -/
noncomputable def amortizedTowerAux (step : ℕ → Preparation (V n) → Preparation (V n)) (ℓ : ℕ)
    (start : Preparation (V n)) : ℕ → Preparation (V n)
  | 0 => start
  | h + 1 => step (ℓ - 1 - h) (amortizedTowerAux step ℓ start h)

/-- Level-`j` preparation circuit of the amortized tower (`0 ≤ j < ℓ`). -/
noncomputable def amortizedTower (step : ℕ → Preparation (V n) → Preparation (V n)) (ℓ : ℕ)
    (start : Preparation (V n)) (j : ℕ) : Preparation (V n) :=
  amortizedTowerAux step ℓ start (ℓ - 1 - j)

/-- Whole-tower `Repeats` for `amortizedTowerAux`: if each level-`j` step repeats its input `w j` times,
height `h` uses exactly `amortizedWidth w ℓ h` copies of `start`. -/
theorem amortizedTowerAux_repeats {step : ℕ → Preparation (V n) → Preparation (V n)} {w : ℕ → ℕ}
    (ℓ : ℕ) (start : Preparation (V n))
    (hstep : ∀ j P h, P.Repeats start h → (step j P).Repeats start (w j * h)) :
    ∀ h, (amortizedTowerAux step ℓ start h).Repeats start (amortizedWidth w ℓ h)
  | 0 => Preparation.Repeats.refl
  | h + 1 => hstep (ℓ - 1 - h) _ _ (amortizedTowerAux_repeats ℓ start hstep h)

/-- Whole-tower `Repeats` for `amortizedTower`: level `j` uses `amortizedWidth w ℓ (ℓ - 1 - j)` copies of `start`. -/
theorem amortizedTower_repeats {step : ℕ → Preparation (V n) → Preparation (V n)} {w : ℕ → ℕ}
    (ℓ : ℕ) (start : Preparation (V n))
    (hstep : ∀ j P h, P.Repeats start h → (step j P).Repeats start (w j * h)) (j : ℕ) :
    (amortizedTower step ℓ start j).Repeats start (amortizedWidth w ℓ (ℓ - 1 - j)) :=
  amortizedTowerAux_repeats ℓ start hstep (ℓ - 1 - j)

/-- Exact total `start` copy count for the full `ℓ`-level `find` circuit driven by `amortizedTower`,
via `P01`'s `Strings.copies_find`. -/
theorem amortizedTower_find_copies (ℓ : ℕ) {μ : ℕ → ℕ} (φ : ∀ j, V (μ j) → Γ)
    {step : ℕ → Preparation (V n) → Preparation (V n)} {w : ℕ → ℕ}
    {start : Preparation (V n)} {a : ℕ}
    (hstep : ∀ j P h, P.Repeats start h → (step j P).Repeats start (w j * h))
    (once : start.circuit.Applies a 1 1) :
    let copies : ℕ := ∑ l ∈ Finset.range ℓ, muBar ℓ μ * (1 + muBelow μ l) * amortizedWidth w ℓ (ℓ - 1 - l)
    ((Strings.of e).find ℓ (fun j z => e (φ j z)) (amortizedTower step ℓ start)).circuit.Applies a copies copies :=
  (Strings.of e).copies_find (fun j z => e (φ j z)) (amortizedTower_repeats ℓ start hstep) once

/-- Whole-tower `Preparation.Near` for `amortizedTowerAux` given a per-level `Near` preservation bound
with branching factor `w j` and step error `η j`. -/
theorem amortizedTowerAux_near {ℓ : ℕ} {μ : ℕ → ℕ} {S : ℕ → Subgroup Γ} {φ : ∀ j, V (μ j) → Γ}
    (hS : IsSeries ℓ μ S φ) {step : ℕ → Preparation (V n) → Preparation (V n)} {w : ℕ → ℕ}
    {H : Subgroup Γ} {start : Preparation (V n)} {δ₀ : ℝ}
    (hstart : start.Near (regular e) H δ₀)
    (hnear : ∀ j < ℓ, ∀ P δ, P.Near (regular e) (H ⊔ S (j + 1)) δ →
      (step j P).Near (regular e) (H ⊔ S j) ((w j : ℕ) * δ)) :
    ∀ h < ℓ, (amortizedTowerAux step ℓ start h).Near (regular e) (H ⊔ S (ℓ - h))
      ((amortizedWidth w ℓ h : ℕ) * δ₀) := by
  intro h
  induction h with
  | zero =>
    intro _
    simpa [amortizedTowerAux, amortizedWidth, hS.bot] using hstart
  | succ h ih =>
    intro hh
    have ih' := ih (by omega)
    have hidx : ℓ - 1 - h < ℓ := by omega
    have heq1 : ℓ - 1 - h + 1 = ℓ - h := by omega
    have heq2 : ℓ - 1 - h = ℓ - (h + 1) := by omega
    rw [← heq1] at ih'
    have hs := hnear (ℓ - 1 - h) hidx _ _ ih'
    rw [← heq2]
    simpa [amortizedTowerAux, amortizedWidth, Nat.cast_mul, mul_assoc] using hs

/-- Whole-algorithm generator recovery (`P01`'s `Stab.find_output`) for `amortizedTower`. -/
theorem amortizedTower_finds_generators {ℓ : ℕ} {μ : ℕ → ℕ} {S : ℕ → Subgroup Γ}
    {φ : ∀ j, V (μ j) → Γ} (hS : IsSeries ℓ μ S φ)
    {step : ℕ → Preparation (V n) → Preparation (V n)} {w : ℕ → ℕ}
    {H : Subgroup Γ} {start : Preparation (V n)} {δ₀ : ℝ}
    (hstart : start.Near (regular e) H δ₀)
    (hnear : ∀ j < ℓ, ∀ P δ, P.Near (regular e) (H ⊔ S (j + 1)) δ →
      (step j P).Near (regular e) (H ⊔ S j) ((w j : ℕ) * δ)) :
    ∃ K, ((Strings.of e).find ℓ (fun j z => e (φ j z)) (amortizedTower step ℓ start)).HasLaw K ∧
      FindsGenerators e K H (muBelow μ ℓ)
        (1 / 16 + muBar ℓ μ * ∑ l ∈ Finset.range ℓ,
          (1 + muBelow μ l) * ((amortizedWidth w ℓ (ℓ - 1 - l) : ℕ) * δ₀)) := by
  refine p01_sieve_descent_generic e hS ?_
  intro j hj
  have h := amortizedTowerAux_near e hS hstart hnear (ℓ - 1 - j) (by omega)
  have heq : ℓ - (ℓ - 1 - j) = j + 1 := by omega
  simpa [amortizedTower, heq] using h

/-- Concrete speedup of the amortized basis-pool width (`w = 346`) over the unamortized
central width (`μ + 1 = 689`) across `κ = 10` levels for `ML-KEM-512` (`> 2^9 = 512×` fewer copies). -/
theorem amortizedWidth_346_vs_689_mlkem512 :
    amortizedWidth (fun _ => 346) 10 10 * 2 ^ 9 < towerWidth (fun _ => 688) 10 10 := by
  simp only [amortizedWidth, towerWidth]; norm_num

end CentralTower

end QL.MLKEMn256
