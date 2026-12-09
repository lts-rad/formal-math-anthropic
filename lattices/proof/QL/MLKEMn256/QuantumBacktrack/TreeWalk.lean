import Mathlib.Analysis.InnerProductSpace.PiL2
import QL.MLKEMn256.QuantumBacktrack.SpectralGap

/-!
# Montanaro's Quantum Walk on a Finite Rooted Backtracking Tree

Formalization of Montanaro (arXiv:1509.02374v2, Sections 2.1–2.2, Lemmas 4–6):
- A finite rooted tree `RootedTree V` with root `root`, parent map `parent`, depth function `depth`,
  and depth bound `maxDepth ≥ 1`.
- Local diffusion states `|ψ_x⟩` (`psi T x`) with root weight `√maxDepth` on children of `root`
  and uniform weight on every non-root star `star x = {x} ∪ children x`.
- Bipartite orthogonal projectors `PA = I - QA` (even depths `A`) and `PB = I - QB` (odd depths `B`),
  and Montanaro's quantum walk operator `walkOp T marked = reflectionOf PB ∘ reflectionOf PA`.
- **Marked case** (`marked_specProj_zero_lower_bound`): If there exists a marked vertex `m`,
  then there is a `+1`-eigenvector `|φ⟩` supported on the root-to-`m` path with
  `‖φ‖² ≤ 2` and `⟨r | φ⟩ = 1`, hence `1 / 2 ≤ ‖sd.specProj 0 |r⟩‖²`.
- **Unmarked case** (`unmarked_specProj_upper_bound`): If no vertex is marked, then the witness
  `|η⟩ = |r⟩ + √maxDepth ∑_{v ≠ r} |v⟩` satisfies `PA |η⟩ = 0`, `PB |η⟩ = |r⟩`, and
  `‖η‖² ≤ maxDepth · |V|`, so by the Effective Spectral Gap Lemma (`effective_spectral_gap`),
  `‖sd.specProj χ |r⟩‖ ≤ χ · √(maxDepth · |V|)` for every `χ ≥ 0`.

Zero `sorry`, zero `admit`, zero `native_decide`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators InnerProductSpace ComplexConjugate

namespace QL.MLKEMn256.QuantumBacktrack

/-! ## Section 1: Finite Rooted Trees -/

/-- A finite rooted tree on vertex type `V` with explicit parent and depth functions. -/
structure RootedTree (V : Type*) [Fintype V] [DecidableEq V] where
  root : V
  parent : V → V
  depth : V → ℕ
  maxDepth : ℕ
  depth_root : depth root = 0
  parent_root : parent root = root
  depth_parent_succ : ∀ x : V, x ≠ root → depth x = depth (parent x) + 1
  depth_le : ∀ x : V, depth x ≤ maxDepth
  maxDepth_pos : 0 < maxDepth

namespace RootedTree

variable {V : Type*} [Fintype V] [DecidableEq V] (T : RootedTree V)

theorem depth_eq_zero_iff (x : V) : T.depth x = 0 ↔ x = T.root := by
  constructor
  · intro h
    by_contra hne
    have hs := T.depth_parent_succ x hne
    omega
  · rintro rfl
    exact T.depth_root

theorem parent_ne_self {x : V} (hx : x ≠ T.root) : T.parent x ≠ x := by
  intro heq
  have hs := T.depth_parent_succ x hx
  rw [heq] at hs
  omega

/-- The finite set of children of `x`. -/
def children (x : V) : Finset V :=
  Finset.univ.filter (fun y => y ≠ T.root ∧ T.parent y = x)

/-- Number of children of `x`. -/
def deg (x : V) : ℕ := (T.children x).card

/-- The star `{x} ∪ children x` around `x`. -/
def star (x : V) : Finset V := insert x (T.children x)

/-- Even-depth vertices (includes `root`). -/
def isA (x : V) : Prop := Even (T.depth x)

/-- Odd-depth vertices. -/
def isB (x : V) : Prop := Odd (T.depth x)

instance instDecidablePredIsA : DecidablePred T.isA := fun x =>
  decidable_of_iff (T.depth x % 2 = 0) Nat.even_iff.symm

instance instDecidablePredIsB : DecidablePred T.isB := fun x =>
  decidable_of_iff (T.depth x % 2 = 1) Nat.odd_iff.symm

theorem mem_children_iff {x y : V} :
    y ∈ T.children x ↔ y ≠ T.root ∧ T.parent y = x := by
  simp [children]

theorem root_not_mem_children (x : V) : T.root ∉ T.children x := by
  simp [children]

theorem self_not_mem_children (x : V) : x ∉ T.children x := by
  rw [mem_children_iff]
  rintro ⟨hne, hp⟩
  exact T.parent_ne_self hne hp

theorem depth_of_mem_children {x y : V} (hy : y ∈ T.children x) :
    T.depth y = T.depth x + 1 := by
  rw [mem_children_iff] at hy
  rw [T.depth_parent_succ y hy.1, hy.2]

theorem isA_root : T.isA T.root := by
  simp [isA, T.depth_root]

theorem not_isB_root : ¬ T.isB T.root := by
  simp [isB, T.depth_root]

theorem isA_or_isB (x : V) : T.isA x ∨ T.isB x :=
  Nat.even_or_odd (T.depth x)

theorem not_isA_and_isB {x : V} (hA : T.isA x) (hB : T.isB x) : False :=
  (Nat.not_even_iff_odd.mpr hB) hA

theorem isB_of_mem_children_isA {x y : V} (hx : T.isA x) (hy : y ∈ T.children x) :
    T.isB y := by
  unfold isB
  rw [T.depth_of_mem_children hy]
  exact hx.add_one

theorem isA_of_mem_children_isB {x y : V} (hx : T.isB x) (hy : y ∈ T.children x) :
    T.isA y := by
  unfold isA
  rw [T.depth_of_mem_children hy]
  exact hx.add_one

theorem parent_isA_of_isB {y : V} (hy : T.isB y) : T.isA (T.parent y) := by
  have hne : y ≠ T.root := fun h => T.not_isB_root (h ▸ hy)
  have hd := T.depth_parent_succ y hne
  rcases Nat.even_or_odd (T.depth (T.parent y)) with he | ho
  · exact he
  · exfalso
    have he2 : Even (T.depth y) := hd ▸ ho.add_one
    exact T.not_isA_and_isB he2 hy

theorem parent_isB_of_isA_ne_root {y : V} (hy : T.isA y) (hne : y ≠ T.root) :
    T.isB (T.parent y) := by
  have hd := T.depth_parent_succ y hne
  rcases Nat.even_or_odd (T.depth (T.parent y)) with he | ho
  · exfalso
    have ho2 : Odd (T.depth y) := hd ▸ he.add_one
    exact T.not_isA_and_isB hy ho2
  · exact ho

theorem star_disjoint_of_isA {x₁ x₂ : V} (h₁ : T.isA x₁) (h₂ : T.isA x₂) (hne : x₁ ≠ x₂) :
    Disjoint (T.star x₁) (T.star x₂) := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  rw [star, Finset.mem_insert] at hz₁ hz₂
  rcases hz₁ with rfl | hz₁
  · rcases hz₂ with rfl | hz₂
    · exact hne rfl
    · exact T.not_isA_and_isB h₁ (T.isB_of_mem_children_isA h₂ hz₂)
  · rcases hz₂ with rfl | hz₂
    · exact T.not_isA_and_isB h₂ (T.isB_of_mem_children_isA h₁ hz₁)
    · rw [mem_children_iff] at hz₁ hz₂
      exact hne (hz₁.2.symm.trans hz₂.2)

theorem star_disjoint_of_isB {x₁ x₂ : V} (h₁ : T.isB x₁) (h₂ : T.isB x₂) (hne : x₁ ≠ x₂) :
    Disjoint (T.star x₁) (T.star x₂) := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  rw [star, Finset.mem_insert] at hz₁ hz₂
  rcases hz₁ with rfl | hz₁
  · rcases hz₂ with rfl | hz₂
    · exact hne rfl
    · exact T.not_isA_and_isB (T.isA_of_mem_children_isB h₂ hz₂) h₁
  · rcases hz₂ with rfl | hz₂
    · exact T.not_isA_and_isB (T.isA_of_mem_children_isB h₁ hz₁) h₂
    · rw [mem_children_iff] at hz₁ hz₂
      exact hne (hz₁.2.symm.trans hz₂.2)

theorem root_not_mem_star_of_isB {x : V} (hx : T.isB x) : T.root ∉ T.star x := by
  rw [star, Finset.mem_insert]
  rintro (hr | hc)
  · exact T.not_isB_root (hr ▸ hx)
  · exact T.root_not_mem_children x hc

/-- Iterated parent map: `iterParent T k x` walks `k` steps toward the root. -/
def iterParent : ℕ → V → V
  | 0, x => x
  | k + 1, x => T.parent (iterParent k x)

theorem depth_iterParent (x : V) : ∀ k : ℕ, k ≤ T.depth x → T.depth (T.iterParent k x) = T.depth x - k := by
  intro k
  induction k with
  | zero => intro _; simp [iterParent]
  | succ k ih =>
    intro hk
    have hk' : k ≤ T.depth x := Nat.le_of_succ_le hk
    have hd := ih hk'
    have hne : T.iterParent k x ≠ T.root := by
      intro hroot
      have hz : T.depth (T.iterParent k x) = 0 := hroot ▸ T.depth_root
      omega
    have hs := T.depth_parent_succ (T.iterParent k x) hne
    rw [iterParent]
    omega

theorem iterParent_depth_eq_root (x : V) : T.iterParent (T.depth x) x = T.root := by
  rw [← T.depth_eq_zero_iff]
  have hd := T.depth_iterParent x (T.depth x) le_rfl
  omega

/-- Path vertex at depth `j` along the root-to-`m` path (for `j ≤ depth m`). -/
def pathVertex (m : V) (j : ℕ) : V :=
  T.iterParent (T.depth m - j) m

theorem pathVertex_zero (m : V) : T.pathVertex m 0 = T.root := by
  simp [pathVertex, T.iterParent_depth_eq_root]

theorem pathVertex_depth (m : V) : T.pathVertex m (T.depth m) = m := by
  simp [pathVertex, iterParent]

theorem depth_pathVertex (m : V) {j : ℕ} (hj : j ≤ T.depth m) :
    T.depth (T.pathVertex m j) = j := by
  unfold pathVertex
  have hd := T.depth_iterParent m (T.depth m - j) (Nat.sub_le _ _)
  omega

theorem parent_pathVertex_succ (m : V) {j : ℕ} (hj : j < T.depth m) :
    T.parent (T.pathVertex m (j + 1)) = T.pathVertex m j := by
  unfold pathVertex
  have hsub : T.depth m - j = (T.depth m - (j + 1)) + 1 := by omega
  rw [hsub, iterParent]

theorem pathVertex_succ_mem_children (m : V) {j : ℕ} (hj : j < T.depth m) :
    T.pathVertex m (j + 1) ∈ T.children (T.pathVertex m j) := by
  rw [mem_children_iff]
  refine ⟨?_, T.parent_pathVertex_succ m hj⟩
  intro hroot
  have hd := T.depth_pathVertex m (Nat.succ_le_of_lt hj)
  rw [hroot, T.depth_root] at hd
  omega

theorem pathVertex_injective (m : V) {i j : ℕ} (hi : i ≤ T.depth m) (hj : j ≤ T.depth m)
    (heq : T.pathVertex m i = T.pathVertex m j) : i = j := by
  have h1 := T.depth_pathVertex m hi
  have h2 := T.depth_pathVertex m hj
  rw [heq] at h1
  omega

end RootedTree

/-! ## Section 2: General Orthogonal Projector Helpers -/

section RankOneProj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Rank-one projector `|u⟩⟨u|` along `u`. -/
def rankOneProj (u : E) : E →ₗ[ℂ] E where
  toFun v := ⟪u, v⟫_ℂ • u
  map_add' x y := by rw [inner_add_right, add_smul]
  map_smul' c x := by simp [inner_smul_right, smul_smul]

theorem isOrthProj_sub_id {P : E →ₗ[ℂ] E} (hP : IsOrthProj P) :
    IsOrthProj (LinearMap.id - P) := by
  refine ⟨?_, ?_⟩
  · intro x y
    simp only [LinearMap.sub_apply, LinearMap.id_apply, inner_sub_left, inner_sub_right, hP.1 x y]
  · intro x
    simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, hP.2 x]
    abel

/-- Sum of rank-one projectors onto an orthonormal finite family is an orthogonal projector. -/
theorem isOrthProj_sum_rankOneProj {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (u : ι → E)
    (hnorm : ∀ i ∈ S, ⟪u i, u i⟫_ℂ = 1)
    (horth : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ⟪u i, u j⟫_ℂ = 0) :
    IsOrthProj (∑ i ∈ S, rankOneProj (u i)) := by
  refine ⟨?_, ?_⟩
  · intro x y
    simp only [LinearMap.sum_apply, rankOneProj, LinearMap.coe_mk, AddHom.coe_mk,
      sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, inner_smul_right, ← inner_conj_symm (u i) x, starRingEnd_self_apply]
    ring
  · intro x
    simp only [LinearMap.sum_apply, rankOneProj, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
      map_smul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single i]
    · rw [hnorm i hi, one_smul]
    · intro j hj hji
      rw [horth j hj i hi hji, zero_smul]
    · intro hni; exact absurd hi hni

/-- A `+1`-eigenvector of `U` lies completely in the `0`-phase spectral subspace `specProj 0`. -/
theorem UnitarySpectralData.specProj_zero_of_fixed
    [FiniteDimensional ℂ E] {U : E →ₗ[ℂ] E} (sd : UnitarySpectralData U)
    {φ : E} (hfix : U φ = φ) :
    sd.specProj 0 φ = φ := by
  apply sd.b.repr.injective
  ext k
  simp only [OrthonormalBasis.repr_apply_apply, sd.inner_specProj]
  by_cases hθ : sd.θ k = 0
  · have hle : |sd.θ k| ≤ 0 := by simp [hθ]
    rw [ite_eq_left hle]
  · have hnot : ¬ |sd.θ k| ≤ 0 := by
      intro hle
      exact hθ (abs_nonpos_iff.mp hle)
    rw [ite_eq_right hnot]
    have hinner : ⟪sd.b k, φ⟫_ℂ = Complex.exp (2 * Complex.I * sd.θ k) * ⟪sd.b k, φ⟫_ℂ := by
      have h1 := sd.inner_apply k φ
      rw [hfix] at h1
      exact h1
    have hexp_ne : Complex.exp (2 * Complex.I * sd.θ k) ≠ 1 := by
      intro hexp
      rw [Complex.exp_eq_one_iff] at hexp
      rcases hexp with ⟨m, hm⟩
      have hre : (2 * Complex.I * sd.θ k).im = (m * (2 * Real.pi * Complex.I)).im :=
        congrArg Complex.im hm
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat] at hre
      have hm_eq : sd.θ k = (m : ℝ) * Real.pi := by linarith
      have hlo := (sd.θ_range k).1
      have hhi := (sd.θ_range k).2
      rw [hm_eq] at hlo hhi
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      have hm_gt : (-1 : ℝ) < (m : ℝ) := by nlinarith
      have hm_lt : (m : ℝ) < 1 := by nlinarith
      have hm_zero : m = 0 := by
        have h1 : (-1 : ℤ) < m := by exact_mod_cast hm_gt
        have h2 : m < (1 : ℤ) := by exact_mod_cast hm_lt
        omega
      rw [hm_zero, Int.cast_zero, zero_mul] at hm_eq
      exact hθ hm_eq
    have hmul : (1 - Complex.exp (2 * Complex.I * sd.θ k)) * ⟪sd.b k, φ⟫_ℂ = 0 := by
      linear_combination hinner
    have hne : (1 : ℂ) - Complex.exp (2 * Complex.I * sd.θ k) ≠ 0 := sub_ne_zero.mpr hexp_ne.symm
    exact (mul_eq_zero.mp hmul).resolve_left hne |>.symm

/-- `specProj χ` is self-adjoint. -/
theorem UnitarySpectralData.inner_specProj_left
    [FiniteDimensional ℂ E] {U : E →ₗ[ℂ] E} (sd : UnitarySpectralData U)
    (χ : ℝ) (x y : E) :
    ⟪sd.specProj χ x, y⟫_ℂ = ⟪x, sd.specProj χ y⟫_ℂ := by
  unfold UnitarySpectralData.specProj
  rw [sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_smul_left, inner_smul_right, ← inner_conj_symm (sd.b k) x, starRingEnd_self_apply]
  ring

/-- Projection lower bound onto `specProj 0 v` from any `+1`-eigenvector `φ`. -/
theorem UnitarySpectralData.norm_sq_specProj_zero_ge_of_fixed
    [FiniteDimensional ℂ E] {U : E →ₗ[ℂ] E} (sd : UnitarySpectralData U)
    {φ : E} (hfix : U φ = φ) (v : E) :
    ‖⟪φ, v⟫_ℂ‖ ^ 2 ≤ ‖φ‖ ^ 2 * ‖sd.specProj 0 v‖ ^ 2 := by
  have heq : ⟪φ, v⟫_ℂ = ⟪φ, sd.specProj 0 v⟫_ℂ := by
    conv_lhs => rw [← sd.specProj_zero_of_fixed hfix]
    exact sd.inner_specProj_left 0 φ v
  rw [heq]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) φ (sd.specProj 0 v)
  have hsq : ‖⟪φ, sd.specProj 0 v⟫_ℂ‖ ^ 2 ≤ (‖φ‖ * ‖sd.specProj 0 v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcs 2
  simpa [mul_pow] using hsq

end RankOneProj

/-! ## Section 3: Montanaro's Tree Quantum Walk -/

section TreeWalk

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Standard computational basis vector `|v⟩` in `EuclideanSpace ℂ V`. -/
noncomputable def ket (v : V) : EuclideanSpace ℂ V :=
  EuclideanSpace.single v (1 : ℂ)

omit [Fintype V] in
theorem ket_ofLp (v w : V) : (ket v).ofLp w = if w = v then 1 else 0 := by
  simp [ket, eq_comm]

theorem inner_ket_left (v : V) (ψ : EuclideanSpace ℂ V) :
    ⟪ket v, ψ⟫_ℂ = ψ.ofLp v := by
  simp [ket, EuclideanSpace.inner_single_left]

theorem inner_ket_right (v : V) (ψ : EuclideanSpace ℂ V) :
    ⟪ψ, ket v⟫_ℂ = starRingEnd ℂ (ψ.ofLp v) := by
  simp [ket, EuclideanSpace.inner_single_right]

theorem inner_ket_ket (v w : V) :
    ⟪ket v, ket w⟫_ℂ = if v = w then 1 else 0 := by
  rw [inner_ket_left, ket_ofLp]

theorem norm_ket (v : V) : ‖ket v‖ = 1 := by
  have hsq : ‖ket v‖ ^ 2 = 1 := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (ket v)
    rw [inner_ket_ket, ite_eq_left rfl] at h
    have h2 : ((‖ket v‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      simpa using h.symm
    exact Complex.ofReal_inj.mp h2
  nlinarith [norm_nonneg (ket v)]

/-- Unnormalized local diffusion vector at vertex `x` of `T`. -/
noncomputable def rawPsi (T : RootedTree V) (x : V) : EuclideanSpace ℂ V :=
  if x = T.root then
    ket T.root + (Real.sqrt (T.maxDepth : ℝ) : ℂ) • ∑ y ∈ T.children T.root, ket y
  else
    ket x + ∑ y ∈ T.children x, ket y

/-- Normalization factor `‖rawPsi T x‖`. -/
noncomputable def psiNorm (T : RootedTree V) (x : V) : ℝ :=
  if x = T.root then
    Real.sqrt (1 + (T.maxDepth : ℝ) * (T.deg T.root : ℝ))
  else
    Real.sqrt (1 + (T.deg x : ℝ))

theorem psiNorm_pos (T : RootedTree V) (x : V) : 0 < psiNorm T x := by
  unfold psiNorm
  split_ifs
  · apply Real.sqrt_pos.mpr
    have h1 : (0 : ℝ) ≤ (T.maxDepth : ℝ) * (T.deg T.root : ℝ) := by positivity
    linarith
  · apply Real.sqrt_pos.mpr
    have h1 : (0 : ℝ) ≤ (T.deg x : ℝ) := by positivity
    linarith

theorem rawPsi_ofLp_eq_zero_of_not_mem_star (T : RootedTree V) {x v : V}
    (hv : v ∉ T.star x) : (rawPsi T x).ofLp v = 0 := by
  have hvx : v ≠ x := fun h => hv (by rw [h]; exact Finset.mem_insert_self x _)
  have hvc : v ∉ T.children x := fun h => hv (Finset.mem_insert_of_mem h)
  rw [← inner_ket_left]
  unfold rawPsi
  split_ifs with hxr
  · subst hxr
    rw [inner_add_right, inner_smul_right, inner_sum, inner_ket_ket, ite_eq_right hvx]
    have hsum : ∑ y ∈ T.children T.root, ⟪ket v, ket y⟫_ℂ = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      rw [inner_ket_ket, ite_eq_right]
      rintro rfl
      exact hvc hy
    rw [hsum, mul_zero, add_zero]
  · rw [inner_add_right, inner_sum, inner_ket_ket, ite_eq_right hvx]
    have hsum : ∑ y ∈ T.children x, ⟪ket v, ket y⟫_ℂ = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      rw [inner_ket_ket, ite_eq_right]
      rintro rfl
      exact hvc hy
    rw [hsum, add_zero]

theorem rawPsi_ofLp_self (T : RootedTree V) (x : V) :
    (rawPsi T x).ofLp x = 1 := by
  rw [← inner_ket_left]
  unfold rawPsi
  have hnot := T.self_not_mem_children x
  split_ifs with hxr
  · subst hxr
    rw [inner_add_right, inner_smul_right, inner_sum, inner_ket_ket, ite_eq_left rfl]
    have hsum : ∑ y ∈ T.children T.root, ⟪ket T.root, ket y⟫_ℂ = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      rw [inner_ket_ket, ite_eq_right]
      rintro rfl
      exact hnot hy
    rw [hsum, mul_zero, add_zero]
  · rw [inner_add_right, inner_sum, inner_ket_ket, ite_eq_left rfl]
    have hsum : ∑ y ∈ T.children x, ⟪ket x, ket y⟫_ℂ = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      rw [inner_ket_ket, ite_eq_right]
      rintro rfl
      exact hnot hy
    rw [hsum, add_zero]

theorem rawPsi_ofLp_child (T : RootedTree V) {x y : V} (hy : y ∈ T.children x) :
    (rawPsi T x).ofLp y = if x = T.root then (Real.sqrt (T.maxDepth : ℝ) : ℂ) else 1 := by
  have hyx : y ≠ x := fun h => T.self_not_mem_children x (h ▸ hy)
  rw [← inner_ket_left]
  unfold rawPsi
  split_ifs with hxr
  · subst hxr
    rw [inner_add_right, inner_smul_right, inner_sum, inner_ket_ket, ite_eq_right hyx, zero_add]
    rw [Finset.sum_eq_single y]
    · rw [inner_ket_ket, ite_eq_left rfl, mul_one]
    · intro z _ hzy; rw [inner_ket_ket, ite_eq_right hzy.symm]
    · intro hny; exact absurd hy hny
  · rw [inner_add_right, inner_sum, inner_ket_ket, ite_eq_right hyx, zero_add]
    rw [Finset.sum_eq_single y]
    · rw [inner_ket_ket, ite_eq_left rfl]
    · intro z _ hzy; rw [inner_ket_ket, ite_eq_right hzy.symm]
    · intro hny; exact absurd hy hny

theorem inner_rawPsi_self (T : RootedTree V) (x : V) :
    ⟪rawPsi T x, rawPsi T x⟫_ℂ = ((psiNorm T x : ℂ) ^ 2) := by
  rw [PiLp.inner_apply]
  have hsub : ∀ v ∈ Finset.univ, v ∉ T.star x →
      inner ℂ ((rawPsi T x).ofLp v) ((rawPsi T x).ofLp v) = 0 := by
    intro v _ hv
    rw [rawPsi_ofLp_eq_zero_of_not_mem_star T hv]
    simp
  rw [← Finset.sum_subset (Finset.subset_univ (T.star x)) hsub]
  rw [RootedTree.star, Finset.sum_insert (T.self_not_mem_children x)]
  rw [rawPsi_ofLp_self T x]
  simp only [RCLike.inner_apply, map_one, mul_one]
  unfold psiNorm
  split_ifs with hxr
  · have hsum : ∑ y ∈ T.children x, (rawPsi T x).ofLp y * starRingEnd ℂ ((rawPsi T x).ofLp y) =
        ((T.maxDepth : ℝ) * (T.deg T.root : ℝ) : ℂ) := by
      have hterm : ∀ y ∈ T.children x,
          (rawPsi T x).ofLp y * starRingEnd ℂ ((rawPsi T x).ofLp y) = (T.maxDepth : ℂ) := by
        intro y hy
        rw [rawPsi_ofLp_child T hy, ite_eq_left hxr, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
        simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hxr]
      unfold RootedTree.deg
      push_cast
      ring
    rw [hsum]
    have hnn : (0 : ℝ) ≤ 1 + (T.maxDepth : ℝ) * (T.deg T.root : ℝ) := by positivity
    rw [← Complex.ofReal_pow, Real.sq_sqrt hnn]
    push_cast
    ring
  · have hsum : ∑ y ∈ T.children x, (rawPsi T x).ofLp y * starRingEnd ℂ ((rawPsi T x).ofLp y) =
        (T.deg x : ℂ) := by
      have hterm : ∀ y ∈ T.children x,
          (rawPsi T x).ofLp y * starRingEnd ℂ ((rawPsi T x).ofLp y) = 1 := by
        intro y hy
        rw [rawPsi_ofLp_child T hy, ite_eq_right hxr]
        simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
      rfl
    rw [hsum]
    have hnn : (0 : ℝ) ≤ 1 + (T.deg x : ℝ) := by positivity
    rw [← Complex.ofReal_pow, Real.sq_sqrt hnn]
    push_cast
    ring

/-- Normalized local diffusion state `|ψ_x⟩` at vertex `x`. -/
noncomputable def psi (T : RootedTree V) (x : V) : EuclideanSpace ℂ V :=
  ((psiNorm T x : ℂ)⁻¹) • rawPsi T x

theorem inner_psi_self (T : RootedTree V) (x : V) :
    ⟪psi T x, psi T x⟫_ℂ = 1 := by
  unfold psi
  rw [inner_smul_left, inner_smul_right, inner_rawPsi_self]
  have hpos : (psiNorm T x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (psiNorm_pos T x).ne'
  rw [map_inv₀, Complex.conj_ofReal]
  field_simp [hpos]

theorem inner_psi_eq_zero_of_disjoint (T : RootedTree V) {x₁ x₂ : V}
    (hd : Disjoint (T.star x₁) (T.star x₂)) :
    ⟪psi T x₁, psi T x₂⟫_ℂ = 0 := by
  unfold psi
  rw [inner_smul_left, inner_smul_right]
  have hraw : ⟪rawPsi T x₁, rawPsi T x₂⟫_ℂ = 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hv₁ : v ∈ T.star x₁
    · have hv₂ : v ∉ T.star x₂ := Finset.disjoint_left.mp hd hv₁
      rw [rawPsi_ofLp_eq_zero_of_not_mem_star T hv₂]
      simp
    · rw [rawPsi_ofLp_eq_zero_of_not_mem_star T hv₁]
      simp
  rw [hraw, mul_zero, mul_zero]

/-- Sum of unmarked local diffusion projectors on even-depth vertices `A`. -/
noncomputable def QA (T : RootedTree V) (marked : V → Prop) [DecidablePred marked] :
    EuclideanSpace ℂ V →ₗ[ℂ] EuclideanSpace ℂ V :=
  ∑ x ∈ Finset.univ.filter (fun x => T.isA x ∧ ¬ marked x), rankOneProj (psi T x)

/-- Sum of unmarked local diffusion projectors on odd-depth vertices `B`. -/
noncomputable def QB (T : RootedTree V) (marked : V → Prop) [DecidablePred marked] :
    EuclideanSpace ℂ V →ₗ[ℂ] EuclideanSpace ℂ V :=
  ∑ x ∈ Finset.univ.filter (fun x => T.isB x ∧ ¬ marked x), rankOneProj (psi T x)

/-- Even-depth projector `P_A = I - Q_A`. -/
noncomputable def PA (T : RootedTree V) (marked : V → Prop) [DecidablePred marked] :
    EuclideanSpace ℂ V →ₗ[ℂ] EuclideanSpace ℂ V :=
  LinearMap.id - QA T marked

/-- Odd-depth projector `P_B = I - Q_B`. -/
noncomputable def PB (T : RootedTree V) (marked : V → Prop) [DecidablePred marked] :
    EuclideanSpace ℂ V →ₗ[ℂ] EuclideanSpace ℂ V :=
  LinearMap.id - QB T marked

/-- Montanaro's quantum walk operator `W = R_B ∘ R_A = (2 P_B - I)(2 P_A - I)`. -/
noncomputable def walkOp (T : RootedTree V) (marked : V → Prop) [DecidablePred marked] :
    EuclideanSpace ℂ V →ₗ[ℂ] EuclideanSpace ℂ V :=
  (reflectionOf (PB T marked)).comp (reflectionOf (PA T marked))

theorem isOrthProj_QA (T : RootedTree V) (marked : V → Prop) [DecidablePred marked] :
    IsOrthProj (QA T marked) := by
  refine isOrthProj_sum_rankOneProj _ _ (fun x _ => inner_psi_self T x) ?_
  intro x₁ hx₁ x₂ hx₂ hne
  have hA₁ : T.isA x₁ := (Finset.mem_filter.mp hx₁).2.1
  have hA₂ : T.isA x₂ := (Finset.mem_filter.mp hx₂).2.1
  exact inner_psi_eq_zero_of_disjoint T (T.star_disjoint_of_isA hA₁ hA₂ hne)

theorem isOrthProj_QB (T : RootedTree V) (marked : V → Prop) [DecidablePred marked] :
    IsOrthProj (QB T marked) := by
  refine isOrthProj_sum_rankOneProj _ _ (fun x _ => inner_psi_self T x) ?_
  intro x₁ hx₁ x₂ hx₂ hne
  have hB₁ : T.isB x₁ := (Finset.mem_filter.mp hx₁).2.1
  have hB₂ : T.isB x₂ := (Finset.mem_filter.mp hx₂).2.1
  exact inner_psi_eq_zero_of_disjoint T (T.star_disjoint_of_isB hB₁ hB₂ hne)

theorem isOrthProj_PA (T : RootedTree V) (marked : V → Prop) [DecidablePred marked] :
    IsOrthProj (PA T marked) :=
  isOrthProj_sub_id (isOrthProj_QA T marked)

theorem isOrthProj_PB (T : RootedTree V) (marked : V → Prop) [DecidablePred marked] :
    IsOrthProj (PB T marked) :=
  isOrthProj_sub_id (isOrthProj_QB T marked)

theorem isUnitaryOp_walkOp (T : RootedTree V) (marked : V → Prop) [DecidablePred marked] :
    IsUnitaryOp (walkOp T marked) :=
  unitary_reflection_comp (isOrthProj_PA T marked) (isOrthProj_PB T marked)

/-! ## Section 4: Marked Case (`∃ m, marked m`) — Montanaro Lemma 4 -/

/-- Path eigenvector `|φ_m⟩ = |r⟩ + ∑_{j=1}^{depth m} ((-1)^j / √n) |x_j⟩` (Montanaro Eq. (1)). -/
noncomputable def markedEigenvec (T : RootedTree V) (m : V) : EuclideanSpace ℂ V :=
  ket T.root +
    ∑ j ∈ Finset.Icc 1 (T.depth m),
      (((-1 : ℂ) ^ j) / (Real.sqrt (T.maxDepth : ℝ) : ℂ)) • ket (T.pathVertex m j)

theorem markedEigenvec_ofLp_root (T : RootedTree V) (m : V) :
    (markedEigenvec T m).ofLp T.root = 1 := by
  rw [← inner_ket_left]
  unfold markedEigenvec
  rw [inner_add_right, inner_ket_ket, ite_eq_left rfl, inner_sum]
  have hsum : ∑ j ∈ Finset.Icc 1 (T.depth m),
      ⟪ket T.root, (((-1 : ℂ) ^ j) / (Real.sqrt (T.maxDepth : ℝ) : ℂ)) • ket (T.pathVertex m j)⟫_ℂ = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [inner_smul_right, inner_ket_ket, ite_eq_right]
    · simp
    · intro hroot
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjd : j ≤ T.depth m := (Finset.mem_Icc.mp hj).2
      have hd := T.depth_pathVertex m hjd
      rw [← hroot, T.depth_root] at hd
      omega
  rw [hsum, add_zero]

theorem markedEigenvec_ofLp_path (T : RootedTree V) (m : V) {j : ℕ}
    (hj1 : 1 ≤ j) (hjd : j ≤ T.depth m) :
    (markedEigenvec T m).ofLp (T.pathVertex m j) =
      ((-1 : ℂ) ^ j) / (Real.sqrt (T.maxDepth : ℝ) : ℂ) := by
  rw [← inner_ket_left]
  unfold markedEigenvec
  have hne_root : T.pathVertex m j ≠ T.root := by
    intro hr
    have hd := T.depth_pathVertex m hjd
    rw [hr, T.depth_root] at hd
    omega
  rw [inner_add_right, inner_ket_ket, ite_eq_right hne_root, zero_add, inner_sum]
  rw [Finset.sum_eq_single j]
  · rw [inner_smul_right, inner_ket_ket, ite_eq_left rfl, mul_one]
  · intro i hi hij
    rw [inner_smul_right, inner_ket_ket, ite_eq_right]
    · simp
    · intro heq
      exact hij (T.pathVertex_injective m (Finset.mem_Icc.mp hi).2 hjd heq.symm)
  · intro hnj
    exact absurd (Finset.mem_Icc.mpr ⟨hj1, hjd⟩) hnj

theorem markedEigenvec_ofLp_off_path (T : RootedTree V) (m : V) {v : V}
    (hv : ∀ j ≤ T.depth m, v ≠ T.pathVertex m j) :
    (markedEigenvec T m).ofLp v = 0 := by
  rw [← inner_ket_left]
  unfold markedEigenvec
  have hne_root : v ≠ T.root := by
    simpa [T.pathVertex_zero] using hv 0 (Nat.zero_le _)
  rw [inner_add_right, inner_ket_ket, ite_eq_right hne_root, zero_add, inner_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [inner_smul_right, inner_ket_ket, ite_eq_right (hv j (Finset.mem_Icc.mp hj).2), mul_zero]

/-- For every vertex `x ≠ m`, `⟨ψ_x | φ_m⟩ = 0`. -/
theorem inner_psi_markedEigenvec_eq_zero (T : RootedTree V) {m x : V} (hxm : x ≠ m) :
    ⟪psi T x, markedEigenvec T m⟫_ℂ = 0 := by
  unfold psi
  rw [inner_smul_left]
  suffices hraw : ⟪rawPsi T x, markedEigenvec T m⟫_ℂ = 0 by rw [hraw, mul_zero]
  rw [PiLp.inner_apply]
  have hsub : ∀ v ∈ Finset.univ, v ∉ T.star x →
      inner ℂ ((rawPsi T x).ofLp v) ((markedEigenvec T m).ofLp v) = 0 := by
    intro v _ hv
    rw [rawPsi_ofLp_eq_zero_of_not_mem_star T hv]
    simp
  rw [← Finset.sum_subset (Finset.subset_univ (T.star x)) hsub]
  by_cases hon : ∃ j ≤ T.depth m, x = T.pathVertex m j
  · rcases hon with ⟨j, hjd, rfl⟩
    have hjlt : j < T.depth m := by
      rcases lt_or_eq_of_le hjd with hlt | heq
      · exact hlt
      · subst heq
        exact absurd (T.pathVertex_depth m) hxm
    have hchild : T.pathVertex m (j + 1) ∈ T.children (T.pathVertex m j) :=
      T.pathVertex_succ_mem_children m hjlt
    rw [RootedTree.star, Finset.sum_insert (T.self_not_mem_children _)]
    have hchild_sum :
        ∑ y ∈ T.children (T.pathVertex m j),
          inner ℂ ((rawPsi T (T.pathVertex m j)).ofLp y) ((markedEigenvec T m).ofLp y) =
        inner ℂ ((rawPsi T (T.pathVertex m j)).ofLp (T.pathVertex m (j + 1)))
          ((markedEigenvec T m).ofLp (T.pathVertex m (j + 1))) := by
      rw [Finset.sum_eq_single (T.pathVertex m (j + 1))]
      · intro y hy hyne
        have hoff : ∀ i ≤ T.depth m, y ≠ T.pathVertex m i := by
          intro i hid hyi
          have hdy := T.depth_of_mem_children hy
          rw [T.depth_pathVertex m hjd] at hdy
          rw [hyi, T.depth_pathVertex m hid] at hdy
          exact hyne (by rw [hyi, hdy])
        rw [markedEigenvec_ofLp_off_path T m hoff]
        simp
      · intro hnc; exact absurd hchild hnc
    rw [hchild_sum, rawPsi_ofLp_self, rawPsi_ofLp_child T hchild]
    have hsqrt_ne : (Real.sqrt (T.maxDepth : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr T.maxDepth_pos)).ne'
    by_cases hj0 : j = 0
    · subst hj0
      rw [T.pathVertex_zero, ite_eq_left rfl, markedEigenvec_ofLp_root,
        markedEigenvec_ofLp_path T m le_rfl (Nat.succ_le_of_lt hjlt)]
      simp only [RCLike.inner_apply, map_one, Complex.conj_ofReal, pow_one, mul_one]
      field_simp [hsqrt_ne]
      ring
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hne_root : T.pathVertex m j ≠ T.root := by
        intro hr
        have hd := T.depth_pathVertex m hjd
        rw [hr, T.depth_root] at hd
        omega
      rw [ite_eq_right hne_root, markedEigenvec_ofLp_path T m hj1 hjd,
        markedEigenvec_ofLp_path T m (Nat.le_succ_of_le hj1) (Nat.succ_le_of_lt hjlt)]
      simp only [RCLike.inner_apply, map_one, mul_one, pow_succ]
      ring
  · push Not at hon
    refine Finset.sum_eq_zero fun v hv => ?_
    have hoff : ∀ i ≤ T.depth m, v ≠ T.pathVertex m i := by
      intro i hid hvi
      rw [RootedTree.star, Finset.mem_insert] at hv
      rcases hv with rfl | hvc
      · exact hon i hid hvi
      · rcases Nat.eq_zero_or_pos i with rfl | hipos
        · rw [T.pathVertex_zero] at hvi
          exact T.root_not_mem_children x (hvi ▸ hvc)
        · have hparent_eq : T.parent v = T.pathVertex m (i - 1) := by
            rw [hvi]
            have hlt : i - 1 < T.depth m := by omega
            have h1 := T.parent_pathVertex_succ m hlt
            have heq : i - 1 + 1 = i := by omega
            rwa [heq] at h1
          have hx_eq : x = T.pathVertex m (i - 1) :=
            (T.mem_children_iff.mp hvc).2.symm.trans hparent_eq
          exact hon (i - 1) (by omega) hx_eq
    rw [markedEigenvec_ofLp_off_path T m hoff]
    simp

/-- If `marked m`, then `markedEigenvec T m` is a `+1`-eigenvector of `walkOp T marked`. -/
theorem walkOp_markedEigenvec (T : RootedTree V) (marked : V → Prop) [DecidablePred marked]
    {m : V} (hm : marked m) :
    walkOp T marked (markedEigenvec T m) = markedEigenvec T m := by
  have hQA : QA T marked (markedEigenvec T m) = 0 := by
    unfold QA
    rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxm : x ≠ m := by
      rintro rfl
      exact (Finset.mem_filter.mp hx).2.2 hm
    simp [rankOneProj, inner_psi_markedEigenvec_eq_zero T hxm]
  have hQB : QB T marked (markedEigenvec T m) = 0 := by
    unfold QB
    rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxm : x ≠ m := by
      rintro rfl
      exact (Finset.mem_filter.mp hx).2.2 hm
    simp [rankOneProj, inner_psi_markedEigenvec_eq_zero T hxm]
  have hPA : PA T marked (markedEigenvec T m) = markedEigenvec T m := by
    simp [PA, hQA]
  have hPB : PB T marked (markedEigenvec T m) = markedEigenvec T m := by
    simp [PB, hQB]
  have hRA : reflectionOf (PA T marked) (markedEigenvec T m) = markedEigenvec T m := by
    rw [reflectionOf_apply, hPA, two_smul, add_sub_cancel_right]
  rw [walkOp, LinearMap.comp_apply, hRA, reflectionOf_apply, hPB, two_smul, add_sub_cancel_right]

/-- Squared norm of `markedEigenvec T m` is `1 + depth m / maxDepth ≤ 2`. -/
theorem norm_sq_markedEigenvec_le_two (T : RootedTree V) (m : V) :
    ‖markedEigenvec T m‖ ^ 2 ≤ 2 := by
  have hnorm_sq : ‖markedEigenvec T m‖ ^ 2 =
      ∑ v : V, ‖(markedEigenvec T m).ofLp v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  rw [hnorm_sq]
  let S : Finset V := (Finset.range (T.depth m + 1)).image (T.pathVertex m)
  have hsub : ∀ v ∈ Finset.univ, v ∉ S → ‖(markedEigenvec T m).ofLp v‖ ^ 2 = 0 := by
    intro v _ hv
    have hoff : ∀ j ≤ T.depth m, v ≠ T.pathVertex m j := by
      intro j hjd hveq
      apply hv
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjd), hveq.symm⟩
    rw [markedEigenvec_ofLp_off_path T m hoff]
    simp
  rw [← Finset.sum_subset (Finset.subset_univ S) hsub]
  have hinj : Set.InjOn (T.pathVertex m) (Finset.range (T.depth m + 1) : Set ℕ) := by
    intro i hi j hj heq
    exact T.pathVertex_injective m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) heq
  rw [Finset.sum_image (fun i hi j hj h => hinj hi hj h)]
  rw [Finset.sum_range_succ']
  rw [T.pathVertex_zero, markedEigenvec_ofLp_root, norm_one, one_pow]
  have htail : ∑ j ∈ Finset.range (T.depth m),
      ‖(markedEigenvec T m).ofLp (T.pathVertex m (j + 1))‖ ^ 2 =
      (T.depth m : ℝ) / (T.maxDepth : ℝ) := by
    have hterm : ∀ j ∈ Finset.range (T.depth m),
        ‖(markedEigenvec T m).ofLp (T.pathVertex m (j + 1))‖ ^ 2 = 1 / (T.maxDepth : ℝ) := by
      intro j hj
      have hjlt : j < T.depth m := Finset.mem_range.mp hj
      rw [markedEigenvec_ofLp_path T m (Nat.succ_pos j) (Nat.succ_le_of_lt hjlt)]
      rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, one_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [htail]
  have hle : (T.depth m : ℝ) / (T.maxDepth : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr T.maxDepth_pos)]
    exact_mod_cast T.depth_le m
  linarith

/-- **Montanaro Lemma 4 (Marked Case)**: If there exists a marked vertex `m`, then for any
spectral decomposition `sd` of `walkOp T marked`, the projection of `|r⟩` onto the `+1`-eigenspace
satisfies `1 / 2 ≤ ‖sd.specProj 0 |r⟩‖²`. -/
theorem marked_specProj_zero_lower_bound
    (T : RootedTree V) (marked : V → Prop) [DecidablePred marked]
    (sd : UnitarySpectralData (walkOp T marked))
    (hmarked : ∃ m : V, marked m) :
    (1 / 2 : ℝ) ≤ ‖sd.specProj 0 (ket T.root)‖ ^ 2 := by
  rcases hmarked with ⟨m, hm⟩
  have hfix := walkOp_markedEigenvec T marked hm
  have hge := sd.norm_sq_specProj_zero_ge_of_fixed hfix (ket T.root)
  have hinner : ⟪markedEigenvec T m, ket T.root⟫_ℂ = 1 := by
    rw [inner_ket_right, markedEigenvec_ofLp_root, map_one]
  rw [hinner, norm_one, one_pow] at hge
  have hnorm_le := norm_sq_markedEigenvec_le_two T m
  nlinarith [sq_nonneg ‖sd.specProj 0 (ket T.root)‖]

/-! ## Section 5: Unmarked Case (`∀ x, ¬ marked x`) — Montanaro Lemma 5 -/

/-- Witness vector `|η⟩ = |r⟩ + √maxDepth ∑_{v ≠ r} |v⟩` for the unmarked tree. -/
noncomputable def unmarkedWitness (T : RootedTree V) : EuclideanSpace ℂ V :=
  ket T.root +
    (Real.sqrt (T.maxDepth : ℝ) : ℂ) • ∑ v ∈ Finset.univ.filter (· ≠ T.root), ket v

theorem unmarkedWitness_ofLp (T : RootedTree V) (v : V) :
    (unmarkedWitness T).ofLp v =
      if v = T.root then 1 else (Real.sqrt (T.maxDepth : ℝ) : ℂ) := by
  rw [← inner_ket_left]
  unfold unmarkedWitness
  rw [inner_add_right, inner_smul_right, inner_sum, inner_ket_ket]
  split_ifs with hvr
  · subst hvr
    have hsum : ∑ w ∈ Finset.univ.filter (· ≠ T.root), ⟪ket T.root, ket w⟫_ℂ = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      have hne : w ≠ T.root := (Finset.mem_filter.mp hw).2
      rw [inner_ket_ket, ite_eq_right hne.symm]
    rw [hsum, mul_zero, add_zero]
  · rw [zero_add, Finset.sum_eq_single v]
    · rw [inner_ket_ket, ite_eq_left rfl, mul_one]
    · intro w _ hwv; rw [inner_ket_ket, ite_eq_right hwv.symm]
    · intro hnv; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvr⟩) hnv

theorem inner_rawPsi_unmarkedWitness (T : RootedTree V) (x : V) :
    ⟪rawPsi T x, unmarkedWitness T⟫_ℂ =
      if x = T.root then
        ((psiNorm T T.root : ℂ) ^ 2)
      else
        (Real.sqrt (T.maxDepth : ℝ) : ℂ) * ((psiNorm T x : ℂ) ^ 2) := by
  rw [PiLp.inner_apply]
  have hsub : ∀ v ∈ Finset.univ, v ∉ T.star x →
      inner ℂ ((rawPsi T x).ofLp v) ((unmarkedWitness T).ofLp v) = 0 := by
    intro v _ hv
    rw [rawPsi_ofLp_eq_zero_of_not_mem_star T hv]
    simp
  rw [← Finset.sum_subset (Finset.subset_univ (T.star x)) hsub]
  rw [RootedTree.star, Finset.sum_insert (T.self_not_mem_children x)]
  rw [rawPsi_ofLp_self, unmarkedWitness_ofLp]
  split_ifs with hxr
  · subst hxr
    have hsum : ∑ y ∈ T.children T.root,
        inner ℂ ((rawPsi T T.root).ofLp y) ((unmarkedWitness T).ofLp y) =
        ((T.maxDepth : ℝ) * (T.deg T.root : ℝ) : ℂ) := by
      have hterm : ∀ y ∈ T.children T.root,
          inner ℂ ((rawPsi T T.root).ofLp y) ((unmarkedWitness T).ofLp y) = (T.maxDepth : ℂ) := by
        intro y hy
        have hne : y ≠ T.root := (T.mem_children_iff.mp hy).1
        rw [rawPsi_ofLp_child T hy, ite_eq_left rfl, unmarkedWitness_ofLp, ite_eq_right hne]
        simp only [RCLike.inner_apply, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
        simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      unfold RootedTree.deg
      push_cast
      ring
    rw [hsum]
    simp only [RCLike.inner_apply, map_one, mul_one, psiNorm, ite_true]
    have hnn : (0 : ℝ) ≤ 1 + (T.maxDepth : ℝ) * (T.deg T.root : ℝ) := by positivity
    rw [← Complex.ofReal_pow, Real.sq_sqrt hnn]
    push_cast
    ring
  · have hsum : ∑ y ∈ T.children x,
        inner ℂ ((rawPsi T x).ofLp y) ((unmarkedWitness T).ofLp y) =
        (Real.sqrt (T.maxDepth : ℝ) : ℂ) * (T.deg x : ℂ) := by
      have hterm : ∀ y ∈ T.children x,
          inner ℂ ((rawPsi T x).ofLp y) ((unmarkedWitness T).ofLp y) =
          (Real.sqrt (T.maxDepth : ℝ) : ℂ) := by
        intro y hy
        have hne : y ≠ T.root := (T.mem_children_iff.mp hy).1
        rw [rawPsi_ofLp_child T hy, ite_eq_right hxr, unmarkedWitness_ofLp, ite_eq_right hne]
        simp only [RCLike.inner_apply, map_one, mul_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      unfold RootedTree.deg
      ring
    rw [hsum]
    simp only [RCLike.inner_apply, map_one, mul_one, psiNorm, ite_eq_right hxr]
    have hnn : (0 : ℝ) ≤ 1 + (T.deg x : ℝ) := by positivity
    rw [← Complex.ofReal_pow, Real.sq_sqrt hnn]
    push_cast
    ring

theorem rankOneProj_psi_unmarkedWitness (T : RootedTree V) (x : V) :
    rankOneProj (psi T x) (unmarkedWitness T) =
      if x = T.root then
        rawPsi T T.root
      else
        (Real.sqrt (T.maxDepth : ℝ) : ℂ) • rawPsi T x := by
  simp only [rankOneProj, LinearMap.coe_mk, AddHom.coe_mk, psi, inner_smul_left,
    map_inv₀, Complex.conj_ofReal, inner_rawPsi_unmarkedWitness]
  have hpos : (psiNorm T x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (psiNorm_pos T x).ne'
  split_ifs with hxr
  · subst hxr
    rw [smul_smul]
    have h1 : (psiNorm T T.root : ℂ)⁻¹ * (psiNorm T T.root : ℂ) ^ 2 * (psiNorm T T.root : ℂ)⁻¹ = 1 := by
      field_simp [hpos]
    rw [h1, one_smul]
  · rw [smul_smul]
    have h1 : (psiNorm T x : ℂ)⁻¹ * ((Real.sqrt (T.maxDepth : ℝ) : ℂ) * (psiNorm T x : ℂ) ^ 2) *
        (psiNorm T x : ℂ)⁻¹ = (Real.sqrt (T.maxDepth : ℝ) : ℂ) := by
      field_simp [hpos]
    rw [h1]

/-- When no vertex is marked, `Q_A |η⟩ = |η⟩`, hence `P_A |η⟩ = 0`. -/
theorem PA_unmarkedWitness_eq_zero (T : RootedTree V) (marked : V → Prop) [DecidablePred marked]
    (hunmarked : ∀ x : V, ¬ marked x) :
    PA T marked (unmarkedWitness T) = 0 := by
  suffices hQA : QA T marked (unmarkedWitness T) = unmarkedWitness T by
    simp [PA, hQA]
  apply PiLp.ext
  intro v
  rw [← inner_ket_left, ← inner_ket_left]
  unfold QA
  rw [LinearMap.sum_apply, inner_sum]
  have hfilt : Finset.univ.filter (fun x => T.isA x ∧ ¬ marked x) =
      Finset.univ.filter (fun x => T.isA x) := by
    ext x; simp [hunmarked x]
  rw [hfilt, inner_ket_left, unmarkedWitness_ofLp]
  rcases T.isA_or_isB v with hAv | hBv
  · rw [Finset.sum_eq_single v]
    · rw [rankOneProj_psi_unmarkedWitness]
      split_ifs with hvr
      · subst hvr; rw [inner_ket_left, rawPsi_ofLp_self]
      · rw [inner_smul_right, inner_ket_left, rawPsi_ofLp_self, mul_one]
    · intro x hx hxv
      rw [rankOneProj_psi_unmarkedWitness]
      have hnv : v ∉ T.star x := by
        intro hmem
        exact Finset.disjoint_left.mp (T.star_disjoint_of_isA (Finset.mem_filter.mp hx).2 hAv hxv)
          hmem (Finset.mem_insert_self v _)
      split_ifs with hxr
      · subst hxr; rw [inner_ket_left, rawPsi_ofLp_eq_zero_of_not_mem_star T hnv]
      · rw [inner_smul_right, inner_ket_left, rawPsi_ofLp_eq_zero_of_not_mem_star T hnv, mul_zero]
    · intro hnv; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hAv⟩) hnv
  · have hne_root : v ≠ T.root := fun h => T.not_isB_root (h ▸ hBv)
    rw [ite_eq_right hne_root]
    have hpA : T.isA (T.parent v) := T.parent_isA_of_isB hBv
    have hmem_c : v ∈ T.children (T.parent v) := T.mem_children_iff.mpr ⟨hne_root, rfl⟩
    rw [Finset.sum_eq_single (T.parent v)]
    · rw [rankOneProj_psi_unmarkedWitness]
      split_ifs with hpr
      · rw [inner_ket_left, hpr ▸ hmem_c |> fun hc => rawPsi_ofLp_child T hc, ite_eq_left rfl]
      · rw [inner_smul_right, inner_ket_left, rawPsi_ofLp_child T hmem_c, ite_eq_right hpr, mul_one]
    · intro x hx hxp
      rw [rankOneProj_psi_unmarkedWitness]
      have hnv : v ∉ T.star x := by
        intro hmem
        exact Finset.disjoint_left.mp (T.star_disjoint_of_isA (Finset.mem_filter.mp hx).2 hpA hxp)
          hmem (Finset.mem_insert_of_mem hmem_c)
      split_ifs with hxr
      · subst hxr; rw [inner_ket_left, rawPsi_ofLp_eq_zero_of_not_mem_star T hnv]
      · rw [inner_smul_right, inner_ket_left, rawPsi_ofLp_eq_zero_of_not_mem_star T hnv, mul_zero]
    · intro hnp; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpA⟩) hnp

/-- When no vertex is marked, `Q_B |η⟩ = |η⟩ - |r⟩`, hence `P_B |η⟩ = |r⟩`. -/
theorem PB_unmarkedWitness_eq_root (T : RootedTree V) (marked : V → Prop) [DecidablePred marked]
    (hunmarked : ∀ x : V, ¬ marked x) :
    PB T marked (unmarkedWitness T) = ket T.root := by
  suffices hQB : QB T marked (unmarkedWitness T) = unmarkedWitness T - ket T.root by
    simp [PB, hQB]
  apply PiLp.ext
  intro v
  conv_lhs => rw [← inner_ket_left]
  conv_rhs => rw [← inner_ket_left, inner_sub_right, inner_ket_left, inner_ket_ket]
  unfold QB
  rw [LinearMap.sum_apply, inner_sum]
  have hfilt : Finset.univ.filter (fun x => T.isB x ∧ ¬ marked x) =
      Finset.univ.filter (fun x => T.isB x) := by
    ext x; simp [hunmarked x]
  rw [hfilt, unmarkedWitness_ofLp]
  by_cases hvr : v = T.root
  · subst hvr
    rw [ite_eq_left rfl, ite_eq_left rfl, sub_self]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hBx : T.isB x := (Finset.mem_filter.mp hx).2
    have hxr : x ≠ T.root := fun h => T.not_isB_root (h ▸ hBx)
    rw [rankOneProj_psi_unmarkedWitness, ite_eq_right hxr, inner_smul_right, inner_ket_left,
      rawPsi_ofLp_eq_zero_of_not_mem_star T (T.root_not_mem_star_of_isB hBx), mul_zero]
  · rw [ite_eq_right hvr, ite_eq_right hvr, sub_zero]
    rcases T.isA_or_isB v with hAv | hBv
    · have hpB : T.isB (T.parent v) := T.parent_isB_of_isA_ne_root hAv hvr
      have hpr : T.parent v ≠ T.root := fun h => T.not_isB_root (h ▸ hpB)
      have hmem_c : v ∈ T.children (T.parent v) := T.mem_children_iff.mpr ⟨hvr, rfl⟩
      rw [Finset.sum_eq_single (T.parent v)]
      · rw [rankOneProj_psi_unmarkedWitness, ite_eq_right hpr, inner_smul_right, inner_ket_left,
          rawPsi_ofLp_child T hmem_c, ite_eq_right hpr, mul_one]
      · intro x hx hxp
        have hBx : T.isB x := (Finset.mem_filter.mp hx).2
        have hxr : x ≠ T.root := fun h => T.not_isB_root (h ▸ hBx)
        have hnv : v ∉ T.star x := by
          intro hmem
          exact Finset.disjoint_left.mp (T.star_disjoint_of_isB hBx hpB hxp)
            hmem (Finset.mem_insert_of_mem hmem_c)
        rw [rankOneProj_psi_unmarkedWitness, ite_eq_right hxr, inner_smul_right, inner_ket_left,
          rawPsi_ofLp_eq_zero_of_not_mem_star T hnv, mul_zero]
      · intro hnp; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpB⟩) hnp
    · rw [Finset.sum_eq_single v]
      · rw [rankOneProj_psi_unmarkedWitness, ite_eq_right hvr, inner_smul_right, inner_ket_left,
          rawPsi_ofLp_self, mul_one]
      · intro x hx hxv
        have hBx : T.isB x := (Finset.mem_filter.mp hx).2
        have hxr : x ≠ T.root := fun h => T.not_isB_root (h ▸ hBx)
        have hnv : v ∉ T.star x := by
          intro hmem
          exact Finset.disjoint_left.mp (T.star_disjoint_of_isB hBx hBv hxv)
            hmem (Finset.mem_insert_self v _)
        rw [rankOneProj_psi_unmarkedWitness, ite_eq_right hxr, inner_smul_right, inner_ket_left,
          rawPsi_ofLp_eq_zero_of_not_mem_star T hnv, mul_zero]
      · intro hnv; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hBv⟩) hnv

/-- `‖unmarkedWitness T‖² ≤ maxDepth · |V|`. -/
theorem norm_sq_unmarkedWitness_le (T : RootedTree V) :
    ‖unmarkedWitness T‖ ^ 2 ≤ (T.maxDepth : ℝ) * (Fintype.card V : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ v : V, ‖(unmarkedWitness T).ofLp v‖ ^ 2 ≤ (T.maxDepth : ℝ) := by
    intro v
    rw [unmarkedWitness_ofLp]
    split_ifs
    · rw [norm_one, one_pow]
      exact_mod_cast T.maxDepth_pos
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    ∑ v : V, ‖(unmarkedWitness T).ofLp v‖ ^ 2
        ≤ ∑ _v : V, (T.maxDepth : ℝ) := Finset.sum_le_sum fun v _ => hterm v
    _ = (Fintype.card V : ℝ) * (T.maxDepth : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (T.maxDepth : ℝ) * (Fintype.card V : ℝ) := mul_comm _ _

theorem norm_unmarkedWitness_le (T : RootedTree V) :
    ‖unmarkedWitness T‖ ≤ Real.sqrt ((T.maxDepth : ℝ) * (Fintype.card V : ℝ)) := by
  have hsq := norm_sq_unmarkedWitness_le T
  have hnn : (0 : ℝ) ≤ (T.maxDepth : ℝ) * (Fintype.card V : ℝ) := by positivity
  rw [← Real.sqrt_sq (norm_nonneg (unmarkedWitness T))]
  exact Real.sqrt_le_sqrt hsq

/-- **Montanaro Lemma 5 (Unmarked Case)**: If no vertex in `T` is marked, then for every
spectral decomposition `sd` of `walkOp T marked` and every `χ ≥ 0`,
`‖sd.specProj χ |r⟩‖ ≤ χ · √(maxDepth · |V|)`. -/
theorem unmarked_specProj_upper_bound
    (T : RootedTree V) (marked : V → Prop) [DecidablePred marked]
    (sd : UnitarySpectralData (walkOp T marked))
    (hunmarked : ∀ x : V, ¬ marked x)
    {χ : ℝ} (hχ : 0 ≤ χ) :
    ‖sd.specProj χ (ket T.root)‖ ≤
      χ * Real.sqrt ((T.maxDepth : ℝ) * (Fintype.card V : ℝ)) := by
  have hgap := effective_spectral_gap (isOrthProj_PA T marked) (isOrthProj_PB T marked)
    sd hχ (PA_unmarkedWitness_eq_zero T marked hunmarked)
  rw [PB_unmarkedWitness_eq_root T marked hunmarked] at hgap
  exact hgap.trans (mul_le_mul_of_nonneg_left (norm_unmarkedWitness_le T) hχ)

end TreeWalk

end QL.MLKEMn256.QuantumBacktrack
