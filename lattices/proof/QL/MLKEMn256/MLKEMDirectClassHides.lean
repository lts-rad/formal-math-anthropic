/-
Copyright (c) 2026. All rights reserved.
-/
module

public import QL.MLKEMn256.MLKEMUnitaryKeyRecovery
public import QL.MLKEMn256.MLKEMDirectApproxHides
import QL.P01.Pair.Prepare.Estimates

/-!
# Unconditional `Sieve.Hides` on `MLKEMUnitaryGroup` with `ν = r ≤ 2304` Copies (Zero `hbhat`!)

Directly instantiates `P01`'s `Setup.embedding` (`class_state_hides` in
`QL.P01.Adjoint.Chains.Series`) on `q := mlkemKannanGenQuery A t` with **`ν = r ≤ 2304`**
copies (instead of `nu r q.Rsq ≈ 2^46`!) and pulls back along the injective embedding
`ι := mlkemUnitaryToGam`:

1. **`mlkemKannan_classData_nu_eq_r`**: proves `ClassData q.L q.S s sStar r r` (`ν = r ≤ 2304`)
   unconditionally for every ML-KEM-512 / 768 / 1024 public key `(A, t)`.
2. **`mlkemKannan_unitary_classState_hides`**: proves **exact `Sieve.Hides`** (and hence
   **`ApproxHides` with `ε_orth = 0`**!) for `K_full := hv.setup.barHom.range.comap ι` on
   `MLKEMUnitaryGroup (d + 1 + d) 256 15` for ANY finite storage type `Λ` storing
   `occurring (Cls q.L q.M) q.L q.S (Pair.endStr q.Ω) sStar r r`, with **zero** remaining
   Gaussian-overlap or `hbhat` hypotheses!
-/

public section

namespace QL.MLKEMn256

open QL QL.Adjoint QL.Pair QL.Sieve Matrix Real
open scoped Classical BigOperators

/-- Unconditional `ClassData` on `q := mlkemKannanGenQuery A t` with **`ν = r ≤ 2304`** copies
(down from `nu r q.Rsq ≈ 2^46`), for every ML-KEM-512 / 768 / 1024 public key `(A, t)`. -/
theorem mlkemKannan_classData_nu_eq_r {d : ℕ} (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    (A : Matrix (Fin d) (Fin d) (NegacyclicMod 256 3329))
    (t : Fin d → NegacyclicMod 256 3329) :
    let q := mlkemKannanGenQuery A t
    let r := d * 256 + (d + 1) * 256
    ClassData q.L q.S
      √(aSq r q.Rsq * q.R₁sq : ℚ)
      (radius r (dd r q.Rsq) (aSq r q.Rsq * q.R₁sq))
      r r := by
  intro q r
  have hv : q.Valid := (mlkemPublicGenQuery_validSplit (by omega) (by omega) (mlkemAugMatrix A t)).toValid
  have hβ : q.Bits (leafCount q) := q.bits_leafCount
  have cd := (hv.copyInput hβ).toData.classData
  exact ⟨cd.posDef, cd.lat, cd.card, le_rfl, cd.s_pos, cd.sStar_pos, (hv.copyInput hβ).toData.estimates.spans⟩

/-- **Unconditional Exact `Sieve.Hides` on `MLKEMUnitaryGroup (d + 1 + d) 256 15` (`ν = r ≤ 2304`)**:
Pulls back `P01`'s `Setup.embedding` (`class_state_hides`) along the injective embedding
`ι := mlkemUnitaryToGam` on `q := mlkemKannanGenQuery A t`. For ANY finite type `Λ` with a
`Cls q.L q.M ≃ₗ[ℤ] Cls q.L q.M` action and injective encoding `enc` of `occurring` labels
on `ν = r ≤ 2304` copies, `classState` **unconditionally hides**
`K_full := hv.setup.barHom.range.comap ι` (`Sieve.Hides`, i.e. exact `ε_orth = 0`!). -/
theorem mlkemKannan_unitary_classState_hides {d : ℕ} (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    (A : Matrix (Fin d) (Fin d) (NegacyclicMod 256 3329))
    (t : Fin d → NegacyclicMod 256 3329)
    {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    [MulAction (Cls (mlkemKannanGenQuery A t).L (mlkemKannanGenQuery A t).M ≃ₗ[ℤ]
                Cls (mlkemKannanGenQuery A t).L (mlkemKannanGenQuery A t).M) Λ]
    {enc : Label (Cls (mlkemKannanGenQuery A t).L (mlkemKannanGenQuery A t).M)
      (d * 256 + (d + 1) * 256) (d * 256 + (d + 1) * 256) → Λ}
    (hstores : Stores (.id _)
      (occurring (Cls (mlkemKannanGenQuery A t).L (mlkemKannanGenQuery A t).M)
        (mlkemKannanGenQuery A t).L (mlkemKannanGenQuery A t).S
        (Pair.endStr (mlkemKannanGenQuery A t).Ω)
        (radius (d * 256 + (d + 1) * 256)
          (dd (d * 256 + (d + 1) * 256) (mlkemKannanGenQuery A t).Rsq)
          (aSq (d * 256 + (d + 1) * 256) (mlkemKannanGenQuery A t).Rsq * (mlkemKannanGenQuery A t).R₁sq))
        (d * 256 + (d + 1) * 256) (d * 256 + (d + 1) * 256)) enc) :
    let q := mlkemKannanGenQuery A t
    let r := d * 256 + (d + 1) * 256
    let hv : q.Valid := (mlkemPublicGenQuery_validSplit (by omega) (by omega) (mlkemAugMatrix A t)).toValid
    let ι : MLKEMUnitaryGroup (d + 1 + d) 256 15 →* q.Γ :=
      mlkemUnitaryToGam (by omega) (by omega) (mlkemAugMatrix A t)
    let Δ_U : Sieve.Representation (MLKEMUnitaryGroup (d + 1 + d) 256 15) Λ :=
      ((permRep (Cls q.L q.M ≃ₗ[ℤ] Cls q.L q.M) Λ).comp (Gam.toAut q.L q.M (q.term 0))).comp ι
    Sieve.Hides Δ_U (hv.setup.barHom.range.comap ι)
      (classState q.S (Pair.endStr q.Ω)
        √(aSq r q.Rsq * q.R₁sq : ℚ)
        (radius r (dd r q.Rsq) (aSq r q.Rsq * q.R₁sq))
        (quot q.L q.M) enc) := by
  intro q r hv ι Δ_U
  obtain ⟨-, -, hclass⟩ := hv.setup.embedding
  have hcd := mlkemKannan_classData_nu_eq_r hd2 hd4 A t
  have hhides_gam := hclass hcd hstores
  exact ⟨fun g hg => hhides_gam.one (ι g) hg, fun g hg => hhides_gam.zero (ι g) hg⟩

end QL.MLKEMn256

end
