import Mathlib

open scoped BigOperators

universe u

/-- A layered rooted tree with complex labels that distinguish siblings. -/
structure KempRamgoolamGraph (L : ℕ) where
  size : Fin (L + 1) → ℕ
  root_size : size 0 = 1
  parent : (i : Fin L) → Fin (size i.succ) → Fin (size i.castSucc)
  parent_surjective : ∀ i, Function.Surjective (parent i)
  label : (i : Fin L) → Fin (size i.succ) → ℂ
  sibling_injective : ∀ (i : Fin L) (p q : Fin (size i.succ)),
    parent i p = parent i q → label i p = label i q → p = q

abbrev KempRamgoolamGraph.Node {L : ℕ} (T : KempRamgoolamGraph L)
    (i : Fin (L + 1)) := Fin (T.size i)

abbrev KempRamgoolamGraph.Leaf {L : ℕ} (T : KempRamgoolamGraph L) :=
  T.Node (Fin.last L)

/-- The node at level i on the path from a leaf to the root. -/
def KempRamgoolamGraph.ancestor {L : ℕ} (T : KempRamgoolamGraph L)
    (i : ℕ) (hi : i ≤ L) (b : T.Leaf) : T.Node ⟨i, Nat.lt_succ_of_le hi⟩ :=
  if h : i < L then
    T.parent ⟨i, h⟩ (T.ancestor (i + 1) (Nat.succ_le_of_lt h) b)
  else by
    have heq : i = L := by omega
    subst i
    exact b
termination_by L - i
decreasing_by omega

/-- The maximum number of children of a node in the preceding layer. -/
def KempRamgoolamGraph.maxChildren {L : ℕ} (T : KempRamgoolamGraph L)
    (i : Fin L) : ℕ :=
  Finset.univ.sup fun a : T.Node i.castSucc =>
    (Finset.univ.filter fun b => T.parent i b = a).card

/-- Retain every leaf and recursively retain nodes with sufficiently many retained children.
    The entry at i sets the threshold for children in layer i + 1. -/
def KempRamgoolamGraph.retained {L : ℕ} (T : KempRamgoolamGraph L)
    (d : Fin L → ℕ) (i : ℕ) (hi : i ≤ L) : Finset (T.Node ⟨i, Nat.lt_succ_of_le hi⟩) :=
  if h : i < L then
    let children := T.retained d (i + 1) (Nat.succ_le_of_lt h)
    Finset.univ.filter fun a =>
      d ⟨i, h⟩ ≤ (children.filter fun b => T.parent ⟨i, h⟩ b = a).card
  else Finset.univ
termination_by L - i
decreasing_by omega

abbrev KempRamgoolamGraph.Exponents {L : ℕ} (T : KempRamgoolamGraph L) :=
  (i : Fin L) → Fin (T.maxChildren i)

/-- For each exponent tuple, raise each component by one to obtain its thresholds.
    Keeping the root imposes the first-layer count in (3.5). -/
def KempRamgoolamGraph.columnSet {L : ℕ} (T : KempRamgoolamGraph L) :
    Finset T.Exponents :=
  Finset.univ.filter fun m =>
    0 < (T.retained (fun i => (m i).val + 1) 0 (Nat.zero_le L)).card

abbrev KempRamgoolamGraph.Column {L : ℕ} (T : KempRamgoolamGraph L) :=
  ↥(T.columnSet)

noncomputable def KempRamgoolamGraph.entry {L : ℕ} (T : KempRamgoolamGraph L)
    (b : T.Leaf) (m : T.Column) : ℂ :=
  ∏ i : Fin L,
    T.label i (T.ancestor (i.val + 1) (Nat.succ_le_of_lt i.isLt) b) ^ (m.val i).val

/-- Count threshold tails retaining both roots of the truncation.
    The earlier positions and the roots' own position are fixed at zero in the exponent tuple. -/
noncomputable def KempRamgoolamGraph.multiplicity {L : ℕ} (T : KempRamgoolamGraph L)
    (i : Fin L) (p q : T.Node i.succ) : ℕ := by
  classical
  exact (Finset.univ.filter fun m : T.Exponents =>
    let roots := T.retained (fun j => (m j).val + 1) (i.val + 1) (Nat.succ_le_of_lt i.isLt)
    (∀ j : Fin L, j ≤ i → (m j).val = 0) ∧ p ∈ roots ∧ q ∈ roots).card

noncomputable def KempRamgoolamGraph.factorProduct {L : ℕ} (T : KempRamgoolamGraph L) : ℂ :=
  ∏ i : Fin L, ∏ p : T.Node i.succ,
    ∏ q : T.Node i.succ with p < q ∧ T.parent i p = T.parent i q,
      (T.label i p - T.label i q) ^ T.multiplicity i p q

noncomputable def KempRamgoolamGraph.matrix {L : ℕ} (T : KempRamgoolamGraph L)
    (e : T.Leaf ≃ T.Column) : Matrix T.Leaf T.Leaf ℂ :=
  fun b c => T.entry b (e c)

/-- Sum the leaf projectors under a node. -/
noncomputable def KempRamgoolamGraph.nodeProjector {L : ℕ} (T : KempRamgoolamGraph L)
    {A : Type u} [CommRing A] [Algebra ℂ A] (P : Module.Basis T.Leaf ℂ A)
    (i : Fin L) (a : T.Node i.succ) : A :=
  ∑ b : T.Leaf with T.ancestor (i.val + 1) (Nat.succ_le_of_lt i.isLt) b = a, P b

/-- Weight each level projector by the label of its node. -/
noncomputable def KempRamgoolamGraph.generator {L : ℕ} (T : KempRamgoolamGraph L)
    {A : Type u} [CommRing A] [Algebra ℂ A] (P : Module.Basis T.Leaf ℂ A)
    (i : Fin L) : A :=
  ∑ a : T.Node i.succ, T.label i a • T.nodeProjector P i a

noncomputable def KempRamgoolamGraph.monomial {L : ℕ} (T : KempRamgoolamGraph L)
    {A : Type u} [CommRing A] [Algebra ℂ A] (P : Module.Basis T.Leaf ℂ A)
    (m : T.Column) : A :=
  ∏ i : Fin L, (T.generator P i) ^ (m.val i).val

/-- The two determinant conjectures (6.10)–(6.12), the monomial basis conjecture
    (3.6), and the two changes of coordinates (2.27). -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (T : KempRamgoolamGraph (n + 1)),
    (∀ i : Fin (n + 1), 0 < i.val → T.size i.castSucc < T.size i.succ) →
    ∃ e : T.Leaf ≃ T.Column,
      (∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (T.matrix e).det = (s : ℂ) * T.factorProduct) ∧
      (∀ (i : Fin (n + 1)) (p q : T.Node i.succ),
        p < q → T.parent i p = T.parent i q →
        0 < T.multiplicity i p q ∧ (i.val = n → T.multiplicity i p q = 1)) ∧
      ∀ (A : Type u) [CommRing A] [Algebra ℂ A]
        (P : Module.Basis T.Leaf ℂ A),
        CompleteOrthogonalIdempotents (fun b => P b) →
        ∃ B : Module.Basis T.Column ℂ A,
          (∀ m, B m = T.monomial P m) ∧
          (∀ m, T.monomial P m = ∑ b : T.Leaf, T.entry b m • P b) ∧
          (∀ b, P b = ∑ m : T.Column, (T.matrix e)⁻¹ (e.symm m) b • B m)
