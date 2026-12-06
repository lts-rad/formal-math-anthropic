/-
Copyright (c) 2026. All rights reserved.
-/
import QL.MLKEMn256.MLKEMSmallJBound
import QL.Poly.Bound.Subst
import QL.Poly.Bound.Head

/-!
# Structurally-Recursive (`rfl`-Reducible) Mirror of `QL.Pol` Operations

`QL.Monomial.sorted` calls `List.mergeSort`, which uses well-founded recursion and does not
reduce by `rfl` in Lean's kernel on lists of length ≥ 2. This module defines fuel-based,
structurally-recursive mirrors of `List.merge` and `List.mergeSort` (and the `QL.Pol`
operations that call `QL.Monomial.sorted`) and proves them propositionally equal to the
originals, so that every concrete `QL.Pol` step reduces by `rfl` in Lean's kernel.
-/

namespace QL.MLKEMn256.PolFuel

open QL

/-! ## 1. Fuel-Based `List.merge` and `List.mergeSort` -/

def mergeFuel {α : Type} (le : α → α → Bool) : ℕ → List α → List α → List α
  | _, [], ys => ys
  | _, xs, [] => xs
  | 0, xs, ys => xs ++ ys
  | k + 1, x :: xs, y :: ys =>
    if le x y then x :: mergeFuel le k xs (y :: ys) else y :: mergeFuel le k (x :: xs) ys

theorem merge_eq_fuel {α : Type} (le : α → α → Bool) :
    ∀ (k : ℕ) (xs ys : List α), xs.length + ys.length ≤ k →
      List.merge xs ys le = mergeFuel le k xs ys
  | _, [], ys, _ => by simp [List.merge, mergeFuel]
  | _, x :: xs, [], _ => by simp [List.merge, mergeFuel]
  | 0, _ :: _, _ :: _, h => by simp at h
  | k + 1, x :: xs, y :: ys, h => by
    simp only [List.merge, mergeFuel]
    split_ifs
    · congr 1
      exact merge_eq_fuel le k xs (y :: ys) (by simp only [List.length_cons] at h ⊢; omega)
    · congr 1
      exact merge_eq_fuel le k (x :: xs) ys (by simp only [List.length_cons] at h ⊢; omega)

def mergeSortFuel {α : Type} (le : α → α → Bool) : ℕ → List α → List α
  | _, [] => []
  | _, [a] => [a]
  | 0, l => l
  | k + 1, a :: b :: xs =>
    let l := a :: b :: xs
    let m := (l.length + 1) / 2
    let l1 := mergeSortFuel le k (l.take m)
    let l2 := mergeSortFuel le k (l.drop m)
    mergeFuel le (l1.length + l2.length) l1 l2

theorem mergeSort_eq_fuel_aux {α : Type} (le : α → α → Bool) :
    ∀ (k : ℕ) (l : List α), l.length ≤ k → l.mergeSort le = mergeSortFuel le k l
  | _, [], _ => by simp [mergeSortFuel]
  | _, [a], _ => by simp [mergeSortFuel]
  | 0, _ :: _ :: _, h => by simp at h
  | k + 1, a :: b :: xs, h => by
    rw [List.mergeSort.eq_def]
    simp only [mergeSortFuel]
    have hsplit1 : (List.MergeSort.Internal.splitInTwo ⟨a :: b :: xs, rfl⟩).1.1 =
        (a :: b :: xs).take (((a :: b :: xs).length + 1) / 2) := by
      simp [List.MergeSort.Internal.splitInTwo]
    have hsplit2 : (List.MergeSort.Internal.splitInTwo ⟨a :: b :: xs, rfl⟩).2.1 =
        (a :: b :: xs).drop (((a :: b :: xs).length + 1) / 2) := by
      simp [List.MergeSort.Internal.splitInTwo]
    rw [hsplit1, hsplit2]
    have hlen1 : ((a :: b :: xs).take (((a :: b :: xs).length + 1) / 2)).length ≤ k := by
      simp only [List.length_take, List.length_cons] at h ⊢; omega
    have hlen2 : ((a :: b :: xs).drop (((a :: b :: xs).length + 1) / 2)).length ≤ k := by
      simp only [List.length_drop, List.length_cons] at h ⊢; omega
    rw [mergeSort_eq_fuel_aux le k _ hlen1, mergeSort_eq_fuel_aux le k _ hlen2]
    exact merge_eq_fuel le _ _ _ (le_refl _)

theorem mergeSort_eq_fuel {α : Type} (le : α → α → Bool) (l : List α) :
    l.mergeSort le = mergeSortFuel le l.length l :=
  mergeSort_eq_fuel_aux le l.length l (le_refl _)

/-! ## 2. `rfl`-Reducible `Monomial`, `Tier`, and `Pol` Operations -/

def sortedFuel (A : List Monomial) : List Monomial :=
  let keyed := A.map fun a => (a.sum.weight, a)
  (mergeSortFuel (fun x y => decide (x.1 ≤ y.1)) keyed.length keyed).map (·.2)

theorem sorted_eq_fuel (A : List Monomial) : Monomial.sorted A = sortedFuel A := by
  simp only [Monomial.sorted, sortedFuel, mergeSort_eq_fuel]

def pruneFuel (A : List Monomial) : List Monomial :=
  (sortedFuel A).foldr Monomial.absorb []

theorem prune_eq_fuel (A : List Monomial) : Monomial.prune A = pruneFuel A := by
  simp only [Monomial.prune, pruneFuel, sorted_eq_fuel]

def unionFuel (A B : List Monomial) : List Monomial :=
  let C := if A.length ≤ B.length then A.foldr Monomial.put B else B.foldr Monomial.put A
  if C.length ≤ Monomial.room then C else
    let s := sortedFuel C
    let m := C.length - Monomial.room
    (s.take m).foldr Monomial.absorb (s.drop m)

theorem union_eq_fuel (A B : List Monomial) : Monomial.union A B = unionFuel A B := by
  simp only [Monomial.union, unionFuel, sorted_eq_fuel, List.splitAt_eq]

def productsFuel (A B : List Monomial) : List Monomial :=
  if A = [] then B else if B = [] then A else pruneFuel (A.flatMap fun a => B.map (Monomial.join (· + ·) a))

theorem products_eq_fuel (A B : List Monomial) : Monomial.products A B = productsFuel A B := by
  simp only [Monomial.products, productsFuel, prune_eq_fuel]

def tierMaxFuel (P Q : Tier) : Tier := ⟨Max.max P.factor Q.factor, unionFuel P.monos Q.monos⟩
def tierAddFuel (P Q : Tier) : Tier := ⟨P.factor + Q.factor, unionFuel P.monos Q.monos⟩
def tierMulFuel (P Q : Tier) : Tier := ⟨P.factor * Q.factor, productsFuel P.monos Q.monos⟩
def tierSumHeadFuel (P : Tier) : Tier :=
  ⟨P.factor * .above (P.monos.length + 1) (P.top Tier.whole + 1), pruneFuel (([] :: P.monos).flatMap Tier.bump)⟩
def tierSideFuel (f : Monomial → List Monomial) (P : Tier) : Tier :=
  ⟨P.factor * ⟨0, P.top Tier.whole⟩, pruneFuel (P.monos.flatMap f)⟩

theorem tierMax_eq_fuel (P Q : Tier) : P.max Q = tierMaxFuel P Q := by
  simp only [Tier.max, tierMaxFuel, union_eq_fuel]
theorem tierAdd_eq_fuel (P Q : Tier) : P.add Q = tierAddFuel P Q := by
  simp only [Tier.add, tierAddFuel, union_eq_fuel]
theorem tierMul_eq_fuel (P Q : Tier) : P.mul Q = tierMulFuel P Q := by
  simp only [Tier.mul, tierMulFuel, products_eq_fuel]
theorem tierSumHead_eq_fuel (P : Tier) : P.sumHead = tierSumHeadFuel P := by
  simp only [Tier.sumHead, tierSumHeadFuel, prune_eq_fuel]
theorem tierSide_eq_fuel (f : Monomial → List Monomial) (P : Tier) : P.side f = tierSideFuel f P := by
  simp only [Tier.side, tierSideFuel, prune_eq_fuel]

def polPutFuel (θ : ℕ) (t : Tier) : List Tier → List Tier
  | [] => [t]
  | s :: l =>
    if Pol.near θ s t then tierAddFuel s t :: l
    else
      let p := if s.bits ≤ t.bits then s.cede t else (t.cede s).swap
      p.1 :: polPutFuel θ p.2 l

theorem polPut_eq_fuel (θ : ℕ) (t : Tier) (l : List Tier) : Pol.put θ t l = polPutFuel θ t l := by
  induction l generalizing t with
  | nil => rfl
  | cons s tl ih => simp only [Pol.put, polPutFuel, tierAdd_eq_fuel, ih]

def polJoinFuel (l : List Tier) : List ℕ → List Tier
  | [] => [l.foldr tierAddFuel ⟨1, []⟩]
  | θ :: r =>
    let l' := l.foldr (polPutFuel θ) []
    if l'.length ≤ 3 then l' else polJoinFuel l' r

theorem polJoin_eq_fuel (l : List Tier) (r : List ℕ) : Pol.join l r = polJoinFuel l r := by
  induction r generalizing l with
  | nil =>
    exact congrArg (fun x => [x])
      (congrArg (fun f => l.foldr f ⟨1, []⟩) (funext fun a => funext fun b => tierAdd_eq_fuel a b))
  | cons θ tl ih =>
    have hfold : l.foldr (Pol.put θ) [] = l.foldr (polPutFuel θ) [] :=
      congrArg (fun f => l.foldr f []) (funext fun t => funext fun acc => polPut_eq_fuel θ t acc)
    simp only [Pol.join, polJoinFuel, hfold]
    split_ifs
    · rfl
    · exact ih _

def polSumFuel : List Tier → Pol
  | [] => Pol.one 1 []
  | [t] => ⟨t, []⟩
  | l => match polJoinFuel l [1, 2, 4, 16, 256] with
    | [] => Pol.one 1 []
    | t :: r => ⟨t, r⟩

theorem polSum_eq_fuel (l : List Tier) : Pol.sum l = polSumFuel l := by
  match l with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => simp only [Pol.sum, polSumFuel, polJoin_eq_fuel] ; rfl

def polPairFuel (l : List Tier) : List Tier → List Tier
  | [] => l
  | t :: r => match l.find? (Pol.near 1 t) with
    | some s => tierMaxFuel s t :: polPairFuel (l.erase s) r
    | none => t :: polPairFuel l r

theorem polPair_eq_fuel (l r : List Tier) : Pol.pair l r = polPairFuel l r := by
  induction r generalizing l with
  | nil => rfl
  | cons t tl ih =>
    simp only [Pol.pair, polPairFuel]
    cases h : l.find? (Pol.near 1 t) with
    | none => simp only [ih]
    | some s => simp only [tierMax_eq_fuel, ih]

def polMaxFuel (P Q : Pol) : Pol := polSumFuel (polPairFuel P.tiers Q.tiers)
def polAddFuel (P Q : Pol) : Pol := polSumFuel (P.tiers ++ Q.tiers)
def polMulFuel (P Q : Pol) : Pol := polSumFuel (P.tiers.flatMap fun s => Q.tiers.map (tierMulFuel s))
def polAloneFuel (P : Pol) : List Tier := P.tiers.map (tierMulFuel · ⟨.above P.tiers.length 0, []⟩)
def polPowFuel (P : Pol) (c : ℕ) : Pol := if c = 1 then P else polSumFuel ((polAloneFuel P).map (·.pow c))
def polSumHeadFuel (P : Pol) : Pol := P.map tierSumHeadFuel
def polSideFuel (f : Monomial → List Monomial) (P : Pol) : Pol := P.map (tierSideFuel f)
def polFlatFuel (P : Pol) : Tier := P.rest.foldr tierAddFuel P.first

theorem polMax_eq_fuel (P Q : Pol) : P.max Q = polMaxFuel P Q := by
  simp only [Pol.max, polMaxFuel, polSum_eq_fuel, polPair_eq_fuel]
theorem polAdd_eq_fuel (P Q : Pol) : P.add Q = polAddFuel P Q := by
  simp only [Pol.add, polAddFuel, polSum_eq_fuel]
theorem polMul_eq_fuel (P Q : Pol) : P.mul Q = polMulFuel P Q := by
  simp only [Pol.mul, polMulFuel, polSum_eq_fuel]
  congr 1; refine List.flatMap_congr fun s _ => List.map_congr_left fun t _ => tierMul_eq_fuel s t
theorem polAlone_eq_fuel (P : Pol) : P.alone = polAloneFuel P := by
  simp only [Pol.alone, polAloneFuel]
  exact List.map_congr_left fun t _ => tierMul_eq_fuel t _
theorem polPow_eq_fuel (P : Pol) (c : ℕ) : P.pow c = polPowFuel P c := by
  simp only [Pol.pow, polPowFuel, polSum_eq_fuel, polAlone_eq_fuel]
theorem polSumHead_eq_fuel (P : Pol) : P.sumHead = polSumHeadFuel P := by
  simp only [Pol.sumHead, polSumHeadFuel, Pol.map, tierSumHead_eq_fuel]
  congr 1; exact List.map_congr_left fun t _ => tierSumHead_eq_fuel t
theorem polSide_eq_fuel (f : Monomial → List Monomial) (P : Pol) : P.side f = polSideFuel f P := by
  simp only [Pol.side, polSideFuel, Pol.map, tierSide_eq_fuel]
  congr 1; exact List.map_congr_left fun t _ => tierSide_eq_fuel f t
theorem polFlat_eq_fuel (P : Pol) : P.flat = polFlatFuel P :=
  congrArg (fun f => P.rest.foldr f P.first) (funext fun a => funext fun b => tierAdd_eq_fuel a b)

def polPowerFuel (P : Pol) (e : Power) : Pol :=
  if e.log = 0 then polPowFuel P e.lin else polSumFuel ((polAloneFuel P).map (Tier.power · e))

theorem polPower_eq_fuel (P : Pol) (e : Power) : P.power e = polPowerFuel P e := by
  by_cases h : e.log = 0
  · simp only [Pol.power, polPowerFuel, h, ↓reduceIte, polPow_eq_fuel]
  · simp only [Pol.power, polPowerFuel, h, ↓reduceIte, polSum_eq_fuel, polAlone_eq_fuel]

def polLgFuel (P : Pol) : Pol := polPowerFuel P Power.digits

theorem polLg_eq_fuel (P : Pol) : P.lg = polLgFuel P := by
  simp only [Pol.lg, polLgFuel, polPower_eq_fuel]

def polSubstMonFuel (σ : ℕ → Pol × Pol) : ℕ → Monomial → Pol
  | _, [] => Pol.one 1 []
  | j, [t] => if t.deg = 0 then Pol.one 1 [] else polPowerFuel (σ j).2 t
  | j, a :: b :: r =>
    if a.deg = 0 then polSubstMonFuel σ (j + 1) (b :: r)
    else polMulFuel (polPowerFuel (σ j).1 a) (polSubstMonFuel σ (j + 1) (b :: r))

theorem polSubstMon_eq_fuel (σ : ℕ → Pol × Pol) :
    ∀ (j : ℕ) (m : Monomial), Pol.substMon σ j m = polSubstMonFuel σ j m
  | _, [] => rfl
  | j, [t] => by simp only [Pol.substMon, polSubstMonFuel, polPower_eq_fuel]
  | j, a :: b :: r => by
    change (if a.deg = 0 then Pol.substMon σ (j + 1) (b :: r)
            else ((σ j).1.power a).mul (Pol.substMon σ (j + 1) (b :: r))) =
           (if a.deg = 0 then polSubstMonFuel σ (j + 1) (b :: r)
            else polMulFuel (polPowerFuel (σ j).1 a) (polSubstMonFuel σ (j + 1) (b :: r)))
    by_cases h : a.deg = 0
    · simp only [h, ↓reduceIte]; exact polSubstMon_eq_fuel σ (j + 1) (b :: r)
    · simp only [h, ↓reduceIte]
      rw [polMul_eq_fuel, polPower_eq_fuel, polSubstMon_eq_fuel σ (j + 1) (b :: r)]

def polLargestFuel (l : List Pol) : Pol :=
  if l.all fun P => P.rest.isEmpty && P.first.bits ≤ 6 then ⟨(l.map (·.first)).foldr tierMaxFuel ⟨1, []⟩, []⟩
  else l.foldr polMaxFuel (Pol.one 1 [])

theorem polLargest_eq_fuel (l : List Pol) : Pol.largest l = polLargestFuel l := by
  simp only [Pol.largest, polLargestFuel]
  split_ifs
  · exact congrArg (Pol.mk · [])
      (congrArg (fun f => (l.map (·.first)).foldr f ⟨1, []⟩) (funext fun a => funext fun b => tierMax_eq_fuel a b))
  · exact congrArg (fun f => l.foldr f (Pol.one 1 [])) (funext fun a => funext fun b => polMax_eq_fuel a b)

def polSubstFuel (P : Pol) (σ : ℕ → Pol × Pol) : Pol :=
  polSumFuel (P.tiers.flatMap fun t =>
    (polMulFuel (Pol.one t.factor []) (polLargestFuel (t.monos.map (polSubstMonFuel σ 0)))).tiers)

theorem polSubst_eq_fuel (P : Pol) (σ : ℕ → Pol × Pol) : Pol.subst P σ = polSubstFuel P σ := by
  simp only [Pol.subst, Pol.recall_table, polSubstFuel, polSum_eq_fuel]
  congr 1
  refine List.flatMap_congr fun t _ => ?_
  rw [polMul_eq_fuel, polLargest_eq_fuel]
  congr 3
  exact List.map_congr_left fun m _ => polSubstMon_eq_fuel σ 0 m

end QL.MLKEMn256.PolFuel
