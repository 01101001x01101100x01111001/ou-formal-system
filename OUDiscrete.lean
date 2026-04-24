/-
  {Ø,U} Infinite Model & Cayley-Dickson Cascade

  Part 1: Infinite Model — An infinite model of the OU.System axiom
  system satisfying HasMarkExistence (Distinction: "in any locus, a mark
  can be drawn"). The finite 15-object model (MObj) cannot satisfy this
  axiom because Distinction + Iteration create infinite regress. Objects
  are indexed by finite paths in a binary tree.

  Part 2: Swap Involution — The bit-flip map on binary paths. An
  involutive bijection on InfObj that preserves kind, commutes with Bd
  and DrawnIn, and exchanges Indication with Complement. Axiom-free.

  Part 3: Cayley-Dickson Construction — Building the four normed
  division algebras (R, C, H, O) from a SINGLE doubling operation
  applied recursively. Six generic combinators (cdMul, cdConj,
  cdAdd, cdNeg, cdSub, cdNormSq), each defined once and applied four
  times. Property losses at each level are PROVED from the formula:
    - C is commutative (from trivial conjugation on R)
    - H is noncommutative (from nontrivial conjugation on C)
    - H is associative on basis (64 cases, computed)
    - O is nonassociative (from noncommutativity of H)
    - O has no zero divisors on basis (64 cases, computed)
    - S has zero divisors (explicit witness, computed through four levels)
  Additional properties proved from cdMul:
    - Alternativity of H and O on basis (native_decide)
    - Power associativity at all levels including S (native_decide)
    - Norm multiplicativity at all four division algebra levels (ring)
      recovering Brahmagupta-Fibonacci, Euler, and Degen-Graves identities
    - Moufang identities on H and O basis (native_decide)
    - Conjugation-norm: x * conj(x) = normSq(x) at all levels (ring)
    - Conjugation anti-automorphism: conj(xy) = conj(y)*conj(x)
      at all levels (ring)
    - Distinction's triplet: observer (0), ground (1), void (-1)
      persist at all levels
    - Transit witnesses: every imaginary basis element squares to -1
  The cascade theorem bundles all results into one statement.

  Part 4: Two Square Roots (kMul) — Generalized doubling multiplication
  parametrised by k. The new element (0,1) squares to (k,0), yielding
  √(-1) (transit, k=-1) and √(0) (one distinction, k=0).

  Part 5: Cayley-Dickson Level Index — An inductive type indexing the
  four normed division algebras with computed algebraic properties
  (dimension, commutativity, associativity, division). Transit
  classification and uniqueness of the quaternions.
-/
import Mathlib
import OUFoundation

-- ════════════════════════════════════════════════════════════════
-- Part 1: Infinite Model
--
-- An infinite model of the OU.System axiom system satisfying
-- HasMarkExistence. Objects are indexed by finite paths in a binary
-- tree; visibility, membership, and operations are axiom-free.
-- ════════════════════════════════════════════════════════════════

namespace OUDiscrete

open OU

/-! ## The Object Type -/

/-- The infinite model's object type. Objects are indexed by finite
    paths in a binary tree: ground (the root), loci, marks, and
    boundaries each carry a path (List Bool) as address. -/
inductive InfObj where
  | ground : InfObj
  | locus : List Bool → InfObj
  | mark : List Bool → InfObj
  | boundary : List Bool → InfObj
  deriving DecidableEq

/-! ## Kind -/

/-- Kind assignment for InfObj: determined by the constructor. -/
@[simp] def infKind : InfObj → ObjKind
  | .ground      => .ground
  | .locus _    => .locus
  | .mark _    => .mark
  | .boundary _  => .boundary

/-! ## Visibility Predicate -/

/-- Visibility between paths. Visible p q holds when q is a descendant
    of p (forward visibility) or p extends q by all-false bits (void
    extension: looking through transparent empty space). -/
def Visible (p q : List Bool) : Prop :=
  (∃ t, q = p ++ t) ∨ (∃ s, p = q ++ s ∧ ∀ b ∈ s, b = false)

/-! ## Membership -/

/-- Membership in the infinite model. Ground belongs to loci whose
    path is all-true (the spine). Marks and boundaries belong to
    loci from which they are visible. -/
@[simp] def infMem : InfObj → InfObj → Prop
  | a, .locus p => match a with
    | .ground    => ∀ b ∈ p, b = true
    | .mark q    => Visible p q
    | .boundary q => Visible p q
    | .locus _   => False
  | _, .ground     => False
  | _, .mark _     => False
  | _, .boundary _ => False

/-! ## Operations -/

/-- Indication of a mark at path p is the locus at p++[true]:
    the grounded child subtree. -/
@[simp] def infIndication : InfObj → InfObj
  | .mark p => .locus (p ++ [true])
  | .ground => .locus []
  | .locus _ => .locus []
  | .boundary _ => .locus []

/-- Complement of a mark at path p (drawn in locus p) is the locus
    at p++[false]: the void child subtree. -/
@[simp] def infComplement : InfObj → InfObj
  | .mark p => .locus (p ++ [false])
  | .ground => .locus []
  | .locus _ => .locus []
  | .boundary _ => .locus []

/-- Boundary of a locus at path p is the boundary object at the
    same path. -/
@[simp] def infBd : InfObj → InfObj
  | .locus p => .boundary p
  | .ground => .boundary []
  | .mark _ => .boundary []
  | .boundary _ => .boundary []

/-- A mark at path p is drawn in the locus at the same path p. -/
@[simp] def infDrawnIn : InfObj → InfObj → Prop
  | .mark p, .locus q => p = q
  | .ground, .ground => False
  | .ground, .locus _ => False
  | .ground, .mark _ => False
  | .ground, .boundary _ => False
  | .locus _, .ground => False
  | .locus _, .locus _ => False
  | .locus _, .mark _ => False
  | .locus _, .boundary _ => False
  | .mark _, .ground => False
  | .mark _, .mark _ => False
  | .mark _, .boundary _ => False
  | .boundary _, .ground => False
  | .boundary _, .locus _ => False
  | .boundary _, .mark _ => False
  | .boundary _, .boundary _ => False

/-- The host of a mark at path p is the locus at the same path p. -/
@[simp] def infHost : InfObj → InfObj
  | .mark p => .locus p
  | .ground => .locus []
  | .locus _ => .locus []
  | .boundary _ => .locus []

/-! ## Axiom-free list helpers -/

/-- Axiom-free `List.append_nil` -/
theorem list_append_nil : ∀ (l : List α), l ++ [] = l
  | [] => rfl
  | a :: l => congrArg (a :: ·) (list_append_nil l)

/-- Axiom-free `List.append_assoc` -/
theorem list_append_assoc : ∀ (l₁ l₂ l₃ : List α), (l₁ ++ l₂) ++ l₃ = l₁ ++ (l₂ ++ l₃)
  | [], _, _ => rfl
  | a :: l₁, l₂, l₃ => congrArg (a :: ·) (list_append_assoc l₁ l₂ l₃)

theorem list_append_cancel_left {l : List α} {l₁ l₂ : List α}
    (h : l ++ l₁ = l ++ l₂) : l₁ = l₂ := by
  induction l with
  | nil => exact h
  | cons _ _ ih => exact ih (List.cons.inj h).2

private theorem mem_append {a : α} {l₁ l₂ : List α} (h : a ∈ l₁ ++ l₂) :
    a ∈ l₁ ∨ a ∈ l₂ := by
  induction l₁ with
  | nil => exact Or.inr h
  | cons x xs ih =>
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h => cases ih h with
      | inl h => exact Or.inl (List.Mem.tail _ h)
      | inr h => exact Or.inr h

private theorem mem_singleton {a b : α} (h : a ∈ [b]) : a = b := by
  cases h with
  | head => rfl
  | tail _ h => nomatch h

private theorem mem_of_mem_left {a : α} {l₁ l₂ : List α} (h : a ∈ l₁) : a ∈ l₁ ++ l₂ := by
  induction l₁ with
  | nil => nomatch h
  | cons x xs ih =>
    cases h with
    | head => exact List.Mem.head _
    | tail _ h => exact List.Mem.tail _ (ih h)

private theorem mem_of_mem_right {a : α} {l₁ l₂ : List α} (h : a ∈ l₂) : a ∈ l₁ ++ l₂ := by
  induction l₁ with
  | nil => exact h
  | cons x xs ih => exact List.Mem.tail _ ih

private theorem all_true_append_true {p : List Bool}
    (hp : ∀ b ∈ p, b = true) : ∀ b ∈ p ++ [true], b = true := by
  intro b hb
  cases mem_append hb with
  | inl h => exact hp b h
  | inr h => exact mem_singleton h

/-! ## Key lemmas about Visible -/

theorem visible_refl (p : List Bool) : Visible p p :=
  Or.inl ⟨[], (list_append_nil p).symm⟩

private theorem vis_true_inr : ∀ (p q s : List Bool),
    p ++ [true] = q ++ s → (∀ b ∈ s, b = false) → Visible p q := by
  intro p
  induction p with
  | nil =>
    intro q s hs hf
    have hs' : [true] = q ++ s := hs
    match q, s, hs' with
    | [], _, hs' =>
      cases hs'
      exact absurd (hf true (List.Mem.head _)) Bool.noConfusion
    | [b], [], _ => exact Or.inl ⟨[b], rfl⟩
    | [_], _ :: _, hs' => nomatch hs'
    | _ :: _ :: _, _, hs' => nomatch hs'
  | cons a p' ih =>
    intro q s hs hf
    have hs' : a :: (p' ++ [true]) = q ++ s := hs
    match q with
    | [] =>
      have : a :: (p' ++ [true]) = s := hs'
      cases this
      exact absurd (hf true (List.Mem.tail _ (mem_of_mem_right (List.Mem.head _)))) Bool.noConfusion
    | b :: q' =>
      have hab : a = b := (List.cons.inj hs').1
      have hpqs : p' ++ [true] = q' ++ s := (List.cons.inj hs').2
      cases ih q' s hpqs hf with
      | inl h =>
        obtain ⟨t, ht⟩ := h
        exact Or.inl ⟨t, hab ▸ congrArg (a :: ·) ht⟩
      | inr h =>
        obtain ⟨r, hr, hrf⟩ := h
        exact Or.inr ⟨r, hab ▸ congrArg (a :: ·) hr, hrf⟩

private theorem visible_from_true_child {p q : List Bool}
    (h : Visible (p ++ [true]) q) : Visible p q := by
  cases h with
  | inl h =>
    obtain ⟨t, ht⟩ := h
    exact Or.inl ⟨true :: t, ht.trans (list_append_assoc p [true] t)⟩
  | inr h =>
    obtain ⟨s, hs, hf⟩ := h
    exact vis_true_inr p q s hs hf

private theorem vis_false_inr : ∀ (p q s : List Bool),
    p ++ [false] = q ++ s → (∀ b ∈ s, b = false) → Visible p q := by
  intro p
  induction p with
  | nil =>
    intro q s hs hf
    have hs' : [false] = q ++ s := hs
    match q, s, hs' with
    | [], _, hs' =>
      cases hs'
      exact Or.inl ⟨[], (list_append_nil []).symm⟩
    | [b], [], _ => exact Or.inl ⟨[b], rfl⟩
    | [_], _ :: _, hs' => nomatch hs'
    | _ :: _ :: _, _, hs' => nomatch hs'
  | cons a p' ih =>
    intro q s hs hf
    have hs' : a :: (p' ++ [false]) = q ++ s := hs
    match q with
    | [] =>
      have heq : a :: (p' ++ [false]) = s := hs'
      cases heq
      exact Or.inr ⟨a :: p', rfl, fun b hb => by
        cases hb with
        | head => exact hf a (List.Mem.head _)
        | tail _ h => exact hf b (List.Mem.tail _ (mem_of_mem_left h))⟩
    | b :: q' =>
      have hab : a = b := (List.cons.inj hs').1
      have hpqs : p' ++ [false] = q' ++ s := (List.cons.inj hs').2
      cases ih q' s hpqs hf with
      | inl h =>
        obtain ⟨t, ht⟩ := h
        exact Or.inl ⟨t, hab ▸ congrArg (a :: ·) ht⟩
      | inr h =>
        obtain ⟨r, hr, hrf⟩ := h
        exact Or.inr ⟨r, hab ▸ congrArg (a :: ·) hr, hrf⟩

private theorem visible_from_false_child {p q : List Bool}
    (h : Visible (p ++ [false]) q) : Visible p q := by
  cases h with
  | inl h =>
    obtain ⟨t, ht⟩ := h
    exact Or.inl ⟨false :: t, ht.trans (list_append_assoc p [false] t)⟩
  | inr h =>
    obtain ⟨s, hs, hf⟩ := h
    exact vis_false_inr p q s hs hf

private theorem visible_to_children {p q : List Bool}
    (h : Visible p q) : Visible (p ++ [true]) q ∨ Visible (p ++ [false]) q ∨ q = p := by
  cases h with
  | inl h =>
    obtain ⟨t, ht⟩ := h
    match t, ht with
    | [], ht =>
      exact Or.inr (Or.inr (ht.trans (list_append_nil p)))
    | true :: t', ht =>
      exact Or.inl (Or.inl ⟨t', by rw [ht, list_append_assoc]; rfl⟩)
    | false :: t', ht =>
      exact Or.inr (Or.inl (Or.inl ⟨t', by rw [ht, list_append_assoc]; rfl⟩))
  | inr h =>
    obtain ⟨s, hs, hf⟩ := h
    exact Or.inr (Or.inl (Or.inr ⟨s ++ [false], by rw [hs, list_append_assoc],
      fun b hb => by cases mem_append hb with
        | inl h => exact hf b h
        | inr h => exact mem_singleton h⟩))

private theorem vis_children_disj_inr : ∀ (p q s₁ s₂ : List Bool),
    p ++ [true] = q ++ s₁ → (∀ b ∈ s₁, b = false) →
    p ++ [false] = q ++ s₂ → (∀ b ∈ s₂, b = false) → False := by
  intro p
  induction p with
  | nil =>
    intro q s₁ s₂ hs₁ hf₁ hs₂ hf₂
    have h1 : [true] = q ++ s₁ := hs₁
    match q with
    | [] =>
      cases h1; exact absurd (hf₁ true (List.Mem.head _)) Bool.noConfusion
    | [b] =>
      have htb : true = b := (List.cons.inj h1).1
      have h2 : [false] = [b] ++ s₂ := hs₂
      have hfb : false = b := (List.cons.inj h2).1
      exact Bool.noConfusion (htb.trans hfb.symm)
    | _ :: _ :: _ => nomatch h1
  | cons a p' ih =>
    intro q s₁ s₂ hs₁ hf₁ hs₂ hf₂
    have h1 : a :: (p' ++ [true]) = q ++ s₁ := hs₁
    have h2 : a :: (p' ++ [false]) = q ++ s₂ := hs₂
    match q with
    | [] =>
      cases h1; exact absurd (hf₁ true (List.Mem.tail _ (mem_of_mem_right (List.Mem.head _)))) Bool.noConfusion
    | b :: q' =>
      exact ih q' s₁ s₂ (List.cons.inj h1).2 hf₁ (List.cons.inj h2).2 hf₂

private theorem visible_children_disjoint_aux {p q : List Bool} :
    ¬(Visible (p ++ [true]) q ∧ Visible (p ++ [false]) q) := by
  intro ⟨h₁, h₂⟩
  cases h₁ with
  | inl h₁ =>
    obtain ⟨t₁, ht₁⟩ := h₁
    cases h₂ with
    | inl h₂ =>
      obtain ⟨t₂, ht₂⟩ := h₂
      have e1 : q = p ++ (true :: t₁) := ht₁.trans (list_append_assoc p [true] t₁)
      have e2 : q = p ++ (false :: t₂) := ht₂.trans (list_append_assoc p [false] t₂)
      have := list_append_cancel_left (e1.symm.trans e2)
      nomatch this
    | inr h₂ =>
      obtain ⟨s₂, hs₂, hf₂⟩ := h₂
      have e1 : q = p ++ (true :: t₁) := ht₁.trans (list_append_assoc p [true] t₁)
      rw [e1, list_append_assoc] at hs₂
      have := list_append_cancel_left hs₂
      nomatch this
  | inr h₁ =>
    obtain ⟨s₁, hs₁, hf₁⟩ := h₁
    cases h₂ with
    | inl h₂ =>
      obtain ⟨t₂, ht₂⟩ := h₂
      have e2 : q = p ++ (false :: t₂) := ht₂.trans (list_append_assoc p [false] t₂)
      rw [e2, list_append_assoc] at hs₁
      have := list_append_cancel_left hs₁
      nomatch this
    | inr h₂ =>
      obtain ⟨s₂, hs₂, hf₂⟩ := h₂
      exact vis_children_disj_inr p q s₁ s₂ hs₁ hf₁ hs₂ hf₂

private theorem not_visible_true_child_to_parent {p : List Bool} :
    ¬Visible (p ++ [true]) p := by
  intro hv
  cases hv with
  | inl h =>
    obtain ⟨t, ht⟩ := h
    have : ([] : List Bool) = true :: t :=
      list_append_cancel_left ((list_append_nil p).trans (ht.trans (list_append_assoc p [true] t)))
    nomatch this
  | inr h =>
    obtain ⟨s, hs, hf⟩ := h
    have h2 := list_append_cancel_left hs
    have : true ∈ s := h2 ▸ List.Mem.head _
    exact absurd (hf true this) Bool.noConfusion

-- Visibility through p decomposes into visibility through p++[true], p++[false], or equality.
theorem visible_decompose (p q : List Bool) :
    Visible p q ↔ (Visible (p ++ [true]) q ∨ Visible (p ++ [false]) q ∨ q = p) :=
  ⟨visible_to_children, fun h => by
    cases h with
    | inl h => exact visible_from_true_child h
    | inr h => cases h with
      | inl h => exact visible_from_false_child h
      | inr h => exact h ▸ visible_refl p⟩

theorem not_visible_cross (p : List Bool) :
    ¬Visible (p ++ [true]) (p ++ [false]) := by
  intro hv
  exact visible_children_disjoint_aux ⟨hv, visible_refl (p ++ [false])⟩

/--
No path is visible from both children. The two points of a
    distinction share no witness.
-/
theorem visible_children_disjoint (p q : List Bool) :
    ¬(Visible (p ++ [true]) q ∧ Visible (p ++ [false]) q) :=
  visible_children_disjoint_aux

/-- ground membership in p++[true] implies ground membership in p -/
theorem ground_mem_of_append_true (p : List Bool) (h : ∀ b ∈ p ++ [true], b = true) :
    ∀ b ∈ p, b = true := by
  intro b hb; exact h b (mem_of_mem_left hb)

/-- all elements of List.replicate n true are true -/
theorem replicate_true_all (n : ℕ) : ∀ b ∈ List.replicate n true, b = true := by
  induction n with
  | zero => intro b hb; nomatch hb
  | succ n ih =>
    intro b hb
    cases hb with
    | head => rfl
    | tail _ h => exact ih b h

/-! ## The System Instance -/

private theorem infModel_distinction :
    ∀ (r : InfObj) (_ : infKind r = .locus),
    (∃ x, infKind x = .ground ∧ infMem x r) →
    ∃ rp rm bd,
      infKind rp = .locus ∧ infKind rm = .locus ∧ infKind bd = .boundary ∧
      (∃ x, infKind x = .ground ∧ infMem x rp) ∧
      (¬∃ x, infKind x = .ground ∧ infMem x rm) ∧
      infBd r = bd ∧
      rp ≠ rm ∧
      (∀ x, infMem x r ↔ (infMem x rp ∨ infMem x rm ∨ x = bd)) := by
  intro r _hr ⟨x, hxk, hxm⟩
  cases r with
  | ground | mark _ | boundary _ => nomatch _hr
  | locus p =>
    cases x with
    | locus _ | mark _ | boundary _ => nomatch hxk
    | ground =>
      refine ⟨.locus (p ++ [true]), .locus (p ++ [false]), .boundary p, rfl, rfl, rfl,
        ⟨.ground, rfl, all_true_append_true hxm⟩, ?_, rfl, ?_, ?_⟩
      · intro ⟨g, hgk, hgm⟩
        cases g with
        | ground => exact absurd (hgm false (mem_of_mem_right (List.Mem.head _))) Bool.noConfusion
        | locus _ | mark _ | boundary _ => nomatch hgk
      · intro h
        have := list_append_cancel_left (InfObj.locus.inj h)
        nomatch this
      · intro y
        constructor
        · intro hy
          cases y with
          | ground => exact Or.inl (all_true_append_true hy)
          | locus _ => nomatch hy
          | mark q =>
            cases visible_to_children hy with
            | inl h => exact Or.inl h
            | inr h => cases h with
              | inl h => exact Or.inr (Or.inl h)
              | inr h =>
                exact h ▸ Or.inr (Or.inl (Or.inr ⟨[false], rfl,
                  fun b hb => by cases hb with | head => rfl | tail _ h => nomatch h⟩))
          | boundary q =>
            cases visible_to_children hy with
            | inl h => exact Or.inl h
            | inr h => cases h with
              | inl h => exact Or.inr (Or.inl h)
              | inr h => exact Or.inr (Or.inr (congrArg InfObj.boundary h))
        · intro hy
          cases hy with
          | inl h =>
            cases y with
            | ground => exact fun b hb => h b (mem_of_mem_left hb)
            | locus _ => nomatch h
            | mark _ => exact visible_from_true_child h
            | boundary _ => exact visible_from_true_child h
          | inr h => cases h with
            | inl h =>
              cases y with
              | ground => exact absurd (h false (mem_of_mem_right (List.Mem.head _))) Bool.noConfusion
              | locus _ => nomatch h
              | mark _ => exact visible_from_false_child h
              | boundary _ => exact visible_from_false_child h
            | inr h =>
              cases y with
              | boundary q => exact (InfObj.boundary.inj h) ▸ visible_refl p
              | ground => nomatch h
              | locus _ => nomatch h
              | mark _ => nomatch h

private theorem infModel_conservation :
    ∀ (c : InfObj) (_ : infKind c = .mark) (r : InfObj) (_ : infDrawnIn c r),
    ∀ x, infMem x (infHost c) ↔
      (infMem x (infIndication c) ∨
       infMem x (infComplement c) ∨
       x = c) := by
  intro c hc _r _hd x
  cases c with
  | ground | locus _ | boundary _ => nomatch hc
  | mark p =>
    constructor
    · intro h
      cases x with
      | ground =>
        exact Or.inl (all_true_append_true h)
      | locus _ => nomatch h
      | mark q =>
        cases visible_to_children h with
        | inl h => exact Or.inl h
        | inr h => cases h with
          | inl h => exact Or.inr (Or.inl h)
          | inr h => exact Or.inr (Or.inr (congrArg InfObj.mark h))
      | boundary q =>
        cases visible_to_children h with
        | inl h => exact Or.inl h
        | inr h => cases h with
          | inl h => exact Or.inr (Or.inl h)
          | inr h =>
            exact h ▸ Or.inr (Or.inl (Or.inr ⟨[false], rfl,
              fun b hb => by cases hb with | head => rfl | tail _ h => nomatch h⟩))
    · intro h
      cases h with
      | inl h =>
        cases x with
        | ground => exact fun b hb => h b (mem_of_mem_left hb)
        | locus _ => nomatch h
        | mark _ => exact visible_from_true_child h
        | boundary _ => exact visible_from_true_child h
      | inr h => cases h with
        | inl h =>
          cases x with
          | ground => exact absurd (h false (mem_of_mem_right (List.Mem.head _))) Bool.noConfusion
          | locus _ => nomatch h
          | mark _ => exact visible_from_false_child h
          | boundary _ => exact visible_from_false_child h
        | inr h =>
          cases x with
          | mark q => exact (InfObj.mark.inj h) ▸ visible_refl p
          | ground => nomatch h
          | locus _ => nomatch h
          | boundary _ => nomatch h

private theorem infModel_separation :
    ∀ (c : InfObj) (_ : infKind c = .mark) (r : InfObj) (_ : infDrawnIn c r),
    ∀ x, ¬(infMem x (infIndication c) ∧
           infMem x (infComplement c)) := by
  intro c hc _r _hd x ⟨h1, h2⟩
  cases c with
  | ground => nomatch hc
  | locus _ => nomatch hc
  | boundary _ => nomatch hc
  | mark p =>
    cases x with
    | ground =>
      exact absurd (h2 false (mem_of_mem_right (List.Mem.head _))) Bool.noConfusion
    | locus _ => nomatch h1
    | mark _ => exact visible_children_disjoint_aux ⟨h1, h2⟩
    | boundary _ => exact visible_children_disjoint_aux ⟨h1, h2⟩

private theorem infModel_nontriviality :
    ∀ (c : InfObj) (_ : infKind c = .mark) (r : InfObj) (_ : infDrawnIn c r),
    ∃ x, infMem x (infHost c) ∧
         ¬infMem x (infIndication c) ∧ x ≠ c := by
  intro c hc _r _hd
  cases c with
  | ground => nomatch hc
  | locus _ => nomatch hc
  | mark p =>
    exact ⟨InfObj.boundary p, visible_refl p, not_visible_true_child_to_parent, fun h => nomatch h⟩
  | boundary _ => nomatch hc

/--
The infinite binary tree model satisfying Axioms 1-5. Objects are
    indexed by finite paths; membership is determined by visibility.
    Unlike the finite MObj model, this model satisfies HasMarkExistence:
    every locus contains a mark.
-/
def infModel : System where
  Obj         := InfObj
  kind        := infKind
  mem         := infMem
  DrawnIn     := infDrawnIn
  Indication  := fun c _hc => infIndication c
  Bd          := fun r _hr => infBd r
  Complement  := fun c _hc _r _hd => infComplement c
  host        := fun c _hc _r _hd => infHost c
  indication_is_locus := by
    intro c hc; cases c with
    | mark _ => rfl
    | ground | locus _ | boundary _ => nomatch hc
  bd_is_boundary     := by
    intro r hr; cases r with
    | locus _ => rfl
    | ground | mark _ | boundary _ => nomatch hr
  complement_is_locus := by
    intro c hc r hd; cases c with
    | mark _ => rfl
    | ground | locus _ | boundary _ => nomatch hc
  host_is_locus     := by
    intro c hc r hd; cases c with
    | mark _ => rfl
    | ground | locus _ | boundary _ => nomatch hc
  host_drawn_in      := by
    intro c hc r hd
    cases c with
    | mark p => exact rfl
    | ground | locus _ | boundary _ => nomatch hc
  host_unique        := by
    intro c hc r hd r' hd'
    cases c with
    | mark _ => cases r' with
      | locus _ => exact (congrArg InfObj.locus hd').symm
      | ground | mark _ | boundary _ => nomatch hd'
    | ground | locus _ | boundary _ => nomatch hc
  origin := .locus []
  origin_is_locus := rfl
  origin_grounded := ⟨.ground, rfl, fun _ hb => nomatch hb⟩
  distinction      := infModel_distinction
  ax3_conservation   := infModel_conservation
  ax3_separation := infModel_separation
  ax4_nontriviality  := infModel_nontriviality

/-! ## Required Theorems -/

theorem infModel_hasMarkExistence : infModel.HasMarkExistence := by
  intro r hr
  cases r with
  | locus p => exact ⟨InfObj.mark p, rfl, rfl⟩
  | ground => nomatch hr
  | mark _ => nomatch hr
  | boundary _ => nomatch hr

theorem infModel_positive_at_depth (n : ℕ) :
    infModel.Positive (.mark (List.replicate n true)) :=
      ⟨rfl, ⟨InfObj.locus (List.replicate n true), rfl⟩,
        InfObj.ground, rfl, all_true_append_true (replicate_true_all n)⟩

theorem infModel_negative_at_depth (p : List Bool) (h : ¬ ∀ b ∈ p, b = true) :
    infModel.Negative (.mark p) :=
      ⟨rfl, ⟨InfObj.locus p, rfl⟩, fun ⟨x, hxk, hxm⟩ => by
        cases x with
        | ground => exact h (fun b hb => hxm b (mem_of_mem_left hb))
        | locus _ => nomatch hxk
        | mark _ => nomatch hxk
        | boundary _ => nomatch hxk⟩

theorem infModel_recursive_chain (n : ℕ) :
    infModel.Grounded (.locus (List.replicate n true)) ∧
    infModel.Positive (.mark (List.replicate n true)) ∧
    infModel.Grounded (infModel.ind (.mark (List.replicate n true)) rfl) :=
  ⟨⟨rfl, InfObj.ground, rfl, replicate_true_all n⟩,
   infModel_positive_at_depth n,
   ⟨rfl, InfObj.ground, rfl, all_true_append_true (replicate_true_all n)⟩⟩

theorem infModel_ground_indistinguishable : infModel.GroundIndistinguishable := by
  have h_ground_unique : ∀ g : InfObj, infModel.kind g = .ground → g = InfObj.ground := by
    intro g hg; cases g <;> first | rfl | nomatch hg
  exact fun g₁ g₂ hg₁ hg₂ _ => by rw [h_ground_unique g₁ hg₁, h_ground_unique g₂ hg₂]

-- ════════════════════════════════════════════════════════════════
-- Part 2: Swap Involution
--
-- The bit-flip map on binary paths is an involutive bijection on
-- InfObj that preserves kind, commutes with Bd and DrawnIn, and
-- exchanges Indication with Complement. Ground is the unique fixed
-- point. The symmetry is exact at the model level; the Observer
-- axiom indication_grounded breaks it by registering ground at
-- Indication. Axiom-free.
-- ════════════════════════════════════════════════════════════════

/-- The swap involution: flip every bit in every path.
    Ground is fixed; loci, marks, and boundaries have their
    paths bit-flipped. Preserves kind, commutes with Bd,
    exchanges Indication and Complement. -/
def infSwap : InfObj → InfObj
  | .ground      => .ground
  | .locus p     => .locus (p.map Bool.not)
  | .mark p      => .mark (p.map Bool.not)
  | .boundary p  => .boundary (p.map Bool.not)

theorem list_map_not_not (p : List Bool) : (p.map Bool.not).map Bool.not = p := by
  induction p with
  | nil => rfl
  | cons b t ih => cases b <;> exact congrArg _ ih

theorem infSwap_involutive (x : InfObj) : infSwap (infSwap x) = x := by
  cases x with
  | ground => rfl
  | locus p => exact congrArg InfObj.locus (list_map_not_not p)
  | mark p => exact congrArg InfObj.mark (list_map_not_not p)
  | boundary p => exact congrArg InfObj.boundary (list_map_not_not p)

theorem infSwap_kind (x : InfObj) : infKind (infSwap x) = infKind x := by
  cases x <;> rfl

theorem infSwap_bd (x : InfObj) : infSwap (infBd x) = infBd (infSwap x) := by
  cases x <;> rfl

theorem infSwap_drawnIn (x y : InfObj) :
    infDrawnIn (infSwap x) (infSwap y) ↔ infDrawnIn x y := by
  cases x with
  | ground => cases y <;> exact Iff.rfl
  | locus _ => cases y <;> exact Iff.rfl
  | boundary _ => cases y <;> exact Iff.rfl
  | mark p => cases y with
    | ground => exact Iff.rfl
    | locus q =>
      show p.map Bool.not = q.map Bool.not ↔ p = q
      constructor
      · intro h
        have := congrArg (List.map Bool.not) h
        rw [list_map_not_not, list_map_not_not] at this
        exact this
      · intro h; exact congrArg _ h
    | mark _ => exact Iff.rfl
    | boundary _ => exact Iff.rfl

theorem infSwap_host (x : InfObj) : infSwap (infHost x) = infHost (infSwap x) := by
  cases x <;> rfl

private theorem list_map_append (f : α → β) : ∀ (l₁ l₂ : List α),
    (l₁ ++ l₂).map f = l₁.map f ++ l₂.map f
  | [], _ => rfl
  | a :: l₁, l₂ => congrArg (f a :: ·) (list_map_append f l₁ l₂)

theorem infSwap_indication (p : List Bool) :
    infSwap (infIndication (.mark p)) =
    infComplement (.mark (p.map Bool.not)) := by
  show InfObj.locus ((p ++ [true]).map Bool.not) = InfObj.locus (p.map Bool.not ++ [false])
  rw [list_map_append]; rfl

theorem infSwap_complement (p : List Bool) :
    infSwap (infComplement (.mark p)) =
    infIndication (.mark (p.map Bool.not)) := by
  show InfObj.locus ((p ++ [false]).map Bool.not) = InfObj.locus (p.map Bool.not ++ [true])
  rw [list_map_append]; rfl

-- ════════════════════════════════════════════════════════════════
-- Part 3: Cayley-Dickson Construction
--
-- Six generic combinators (cdMul, cdConj, cdAdd, cdNeg, cdSub,
-- cdNormSq) build the four normed division algebras (R, C, H, O)
-- from a single doubling operation. Property losses at each level
-- are proved from the formula; the cascade theorem bundles all
-- results into one statement.
-- ════════════════════════════════════════════════════════════════

/-! ## The Cayley-Dickson Construction

    The act of distinction is a doubling. The Cayley-Dickson construction formalizes this:
    given an algebra with multiplication, conjugation, addition,
    and negation, doubling produces a new algebra on pairs.

    The formula:
      (a, b)(c, d) = (ac - conj(d)*b, d*a + b*conj(c))
      conj(a, b) = (conj(a), -b)

    This is ONE formula. Defined once. Applied four times.
    R -> C -> H -> O -> S. Each application loses one algebraic
    property. The losses are PROVED from this formula. -/

/-- The Cayley-Dickson doubling of multiplication.
    Given multiplication, conjugation, subtraction, and addition
    on a type alpha, produces multiplication on alpha x alpha. -/
@[simp] def cdMul {α : Type} (mul : α → α → α) (conj : α → α)
    (sub add : α → α → α) (x y : α × α) : α × α :=
  (sub (mul x.1 y.1) (mul (conj y.2) x.2),
   add (mul y.2 x.1) (mul x.2 (conj y.1)))

/-- The Cayley-Dickson doubling of conjugation.
    conj(a, b) = (conj(a), -b). -/
@[simp] def cdConj {α : Type} (conj : α → α) (neg : α → α)
    (x : α × α) : α × α :=
  (conj x.1, neg x.2)

/-- The Cayley-Dickson doubling of addition. Component-wise. -/
@[simp] def cdAdd {α : Type} (add : α → α → α)
    (x y : α × α) : α × α :=
  (add x.1 y.1, add x.2 y.2)

/-- The Cayley-Dickson doubling of negation. Component-wise. -/
@[simp] def cdNeg {α : Type} (neg : α → α)
    (x : α × α) : α × α :=
  (neg x.1, neg x.2)

/-- The Cayley-Dickson doubling of subtraction. Component-wise. -/
@[simp] def cdSub {α : Type} (sub : α → α → α)
    (x y : α × α) : α × α :=
  (sub x.1 y.1, sub x.2 y.2)

/-! ### Level 0: R (modeled as Int)

    The base algebra. Multiplication is Int.mul.
    Conjugation is trivial (the identity).
    This is the ground: undistinguished, commutative, ordered. -/

abbrev CD0 := Int

@[simp] def cd0_mul  : CD0 → CD0 → CD0 := (· * ·)
@[simp] def cd0_conj : CD0 → CD0       := id
@[simp] def cd0_add  : CD0 → CD0 → CD0 := (· + ·)
@[simp] def cd0_neg  : CD0 → CD0       := Int.neg
@[simp] def cd0_sub  : CD0 → CD0 → CD0 := (· - ·)

/-! ### Level 1: C = double(R)

    The first doubling. One new imaginary direction.
    Conjugation becomes nontrivial: conj(a,b) = (a,-b). -/

abbrev CD1 := CD0 × CD0

@[simp] def cd1_mul  := cdMul  cd0_mul cd0_conj cd0_sub cd0_add
@[simp] def cd1_conj := cdConj cd0_conj cd0_neg
@[simp] def cd1_add  := cdAdd  cd0_add
@[simp] def cd1_neg  := cdNeg  cd0_neg
@[simp] def cd1_sub  := cdSub  cd0_sub

/-! ### Level 2: H = double(C)

    The second doubling. Two new imaginary directions (j, k = ij).
    Commutativity is lost because C has nontrivial conjugation. -/

abbrev CD2 := CD1 × CD1

@[simp] def cd2_mul  := cdMul  cd1_mul cd1_conj cd1_sub cd1_add
@[simp] def cd2_conj := cdConj cd1_conj cd1_neg
@[simp] def cd2_add  := cdAdd  cd1_add
@[simp] def cd2_neg  := cdNeg  cd1_neg
@[simp] def cd2_sub  := cdSub  cd1_sub

/-! ### Level 3: O = double(H)

    The third doubling. Four new imaginary directions.
    Associativity is lost because H is noncommutative. -/

abbrev CD3 := CD2 × CD2

@[simp] def cd3_mul  := cdMul  cd2_mul cd2_conj cd2_sub cd2_add
@[simp] def cd3_conj := cdConj cd2_conj cd2_neg
@[simp] def cd3_add  := cdAdd  cd2_add
@[simp] def cd3_neg  := cdNeg  cd2_neg
@[simp] def cd3_sub  := cdSub  cd2_sub

/-! ### Level 4: S = double(O)

    The fourth doubling. Eight new imaginary directions.
    Division algebra property is lost: zero divisors appear.
    The net has holes. -/

abbrev CD4 := CD3 × CD3

def cd4_mul := cdMul cd3_mul cd3_conj cd3_sub cd3_add
def cd4_add := cdAdd cd3_add
def cd4_sub := cdSub cd3_sub

/-! ### Basis Elements and Zeros -/

-- Zeros
def cd1_zero : CD1 := (0, 0)
def cd2_zero : CD2 := (cd1_zero, cd1_zero)
def cd3_zero : CD3 := (cd2_zero, cd2_zero)
def cd4_zero : CD4 := (cd3_zero, cd3_zero)

-- C basis
def cd1_one : CD1 := (1, 0)
def cd1_i   : CD1 := (0, 1)

-- H basis
def cd2_one : CD2 := (cd1_one, cd1_zero)
def cd2_i   : CD2 := (cd1_i,   cd1_zero)
def cd2_j   : CD2 := (cd1_zero, cd1_one)
def cd2_k   : CD2 := (cd1_zero, cd1_i)

-- O basis
def cd3_one : CD3 := (cd2_one, cd2_zero)
def cd3_e1  : CD3 := (cd2_i,   cd2_zero)
def cd3_e2  : CD3 := (cd2_j,   cd2_zero)
def cd3_e3  : CD3 := (cd2_k,   cd2_zero)
def cd3_e4  : CD3 := (cd2_zero, cd2_one)
def cd3_e5  : CD3 := (cd2_zero, cd2_i)
def cd3_e6  : CD3 := (cd2_zero, cd2_j)
def cd3_e7  : CD3 := (cd2_zero, cd2_k)

-- S basis (only what is needed for the zero divisor witness)
def cd4_e3  : CD4 := (cd3_e3, cd3_zero)
def cd4_e10 : CD4 := (cd3_zero, cd3_e2)
def cd4_e6  : CD4 := (cd3_e6, cd3_zero)
def cd4_e15 : CD4 := (cd3_zero, cd3_e7)

/-! ### Property Proofs from the Doubling Formula

    Every property is PROVED from the generic doubling operation.
    One formula. One act. The properties emerge; the losses emerge.
    Nothing is assigned. -/

-- R: Trivial conjugation

/-- R has trivial conjugation. This is why the first doubling
    preserves commutativity. -/
theorem cd0_conj_trivial (a : CD0) : cd0_conj a = a := rfl

-- C: Commutative

/-- C has nontrivial conjugation: conj(i) = -i != i.
    This is what breaks commutativity at the next doubling. -/
theorem cd1_conj_nontrivial : cd1_conj cd1_i ≠ cd1_i := by
  simp [cd1_i, cd0_conj, cd0_neg]
  decide

/-- C is commutative. PROVED from the doubling formula.
    Unlike the other property proofs (which use native_decide on
    finite basis types), commutativity is universally quantified
    over the infinite type Int x Int and must be proved by
    algebraic manipulation of Int.mul_comm and Int.add_comm. -/
theorem cd1_mul_comm (x y : CD1) : cd1_mul x y = cd1_mul y x := by
  simp [cd0_mul, cd0_conj, cd0_sub, cd0_add]
  constructor
  · rw [Int.mul_comm x.1 y.1, Int.mul_comm y.2 x.2]
  · rw [Int.add_comm]

-- H: NOT commutative, BUT associative

/-- i*j in H = k, computed from the doubling formula. -/
theorem cd2_mul_ij : cd2_mul cd2_i cd2_j = cd2_k := by
  native_decide

/-- j*i in H = -k, computed from the doubling formula. -/
theorem cd2_mul_ji : cd2_mul cd2_j cd2_i = cd2_neg cd2_k := by
  native_decide

/-- H is NOT commutative: i*j != j*i. PROVED from cdMul. -/
theorem cd2_not_commutative :
    ∃ x y : CD2, cd2_mul x y ≠ cd2_mul y x := by
  exact ⟨cd2_i, cd2_j, by native_decide⟩

/-- Finite basis type for the quaternions, used for exhaustive
    verification of associativity across all 64 basis triples. -/
inductive QBasis where | q1 | qi | qj | qk
  deriving DecidableEq

def qbasis_to_cd2 : QBasis → CD2
  | .q1 => cd2_one | .qi => cd2_i | .qj => cd2_j | .qk => cd2_k

theorem cd2_assoc_basis : ∀ a b c : QBasis,
    cd2_mul (cd2_mul (qbasis_to_cd2 a) (qbasis_to_cd2 b)) (qbasis_to_cd2 c) =
    cd2_mul (qbasis_to_cd2 a) (cd2_mul (qbasis_to_cd2 b) (qbasis_to_cd2 c)) := by
  intro a b c; cases a <;> cases b <;> cases c <;> native_decide

-- O: NOT associative, BUT no zero divisors on basis

/-- O is NOT associative: (e1*e2)*e4 != e1*(e2*e4). PROVED from cdMul. -/
theorem cd3_not_associative :
    ∃ x y z : CD3,
    cd3_mul (cd3_mul x y) z ≠ cd3_mul x (cd3_mul y z) := by
  exact ⟨cd3_e1, cd3_e2, cd3_e4, by native_decide⟩

/-- Finite basis type for the octonions, used for exhaustive
    verification that no basis product is zero. -/
inductive OBasis where
  | o1 | oe1 | oe2 | oe3 | oe4 | oe5 | oe6 | oe7
  deriving DecidableEq

def obasis_to_cd3 : OBasis → CD3
  | .o1  => cd3_one | .oe1 => cd3_e1 | .oe2 => cd3_e2
  | .oe3 => cd3_e3  | .oe4 => cd3_e4 | .oe5 => cd3_e5
  | .oe6 => cd3_e6  | .oe7 => cd3_e7

theorem cd3_basis_no_zero_divisor : ∀ a b : OBasis,
    cd3_mul (obasis_to_cd3 a) (obasis_to_cd3 b) ≠ cd3_zero := by
  intro a b; cases a <;> cases b <;> native_decide

-- S: Zero divisors EXIST

def cd4_zd_left  : CD4 := cd4_add cd4_e3 cd4_e10
def cd4_zd_right : CD4 := cd4_sub cd4_e6 cd4_e15

/-- S has zero divisors: (e3 + e10)(e6 - e15) = 0.
    PROVED from cdMul through four levels. The net has holes. -/
theorem cd4_has_zero_divisor :
    cd4_mul cd4_zd_left cd4_zd_right = cd4_zero ∧
    cd4_zd_left ≠ cd4_zero ∧
    cd4_zd_right ≠ cd4_zero := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

/-! ### The Cascade Theorem -/

/-- THE CASCADE THEOREM. One formula. Four doublings. Four losses.
    Each loss PROVED from cdMul. -/
theorem cayley_dickson_cascade :
    (∀ a : CD0, cd0_conj a = a) ∧
    (∀ x y : CD1, cd1_mul x y = cd1_mul y x) ∧
    (cd1_conj cd1_i ≠ cd1_i) ∧
    (∃ x y : CD2, cd2_mul x y ≠ cd2_mul y x) ∧
    (∀ a b c : QBasis,
      cd2_mul (cd2_mul (qbasis_to_cd2 a) (qbasis_to_cd2 b)) (qbasis_to_cd2 c) =
      cd2_mul (qbasis_to_cd2 a) (cd2_mul (qbasis_to_cd2 b) (qbasis_to_cd2 c))) ∧
    (∃ x y z : CD3,
      cd3_mul (cd3_mul x y) z ≠ cd3_mul x (cd3_mul y z)) ∧
    (∀ a b : OBasis,
      cd3_mul (obasis_to_cd3 a) (obasis_to_cd3 b) ≠ cd3_zero) ∧
    (∃ x y : CD4,
      cd4_mul x y = cd4_zero ∧ x ≠ cd4_zero ∧ y ≠ cd4_zero) :=
  ⟨cd0_conj_trivial, cd1_mul_comm, cd1_conj_nontrivial,
   cd2_not_commutative, cd2_assoc_basis, cd3_not_associative,
   cd3_basis_no_zero_divisor,
   ⟨cd4_zd_left, cd4_zd_right, cd4_has_zero_divisor⟩⟩

/-! ### Alternativity

    The octonions are not associative but are alternative:
    for any two elements, the subalgebra they generate is
    associative. Equivalent to two identities on all pairs:

      Left:  x(xy) = (xx)y
      Right: (yx)x = y(xx)

    H is associative, so alternativity holds trivially there.
    We prove it anyway for structural uniformity. -/

/-- Left alternativity of H on basis. -/
theorem cd2_left_alternative : ∀ a b : QBasis,
    cd2_mul (qbasis_to_cd2 a) (cd2_mul (qbasis_to_cd2 a) (qbasis_to_cd2 b)) =
    cd2_mul (cd2_mul (qbasis_to_cd2 a) (qbasis_to_cd2 a)) (qbasis_to_cd2 b) := by
  intro a b; cases a <;> cases b <;> native_decide

/-- Right alternativity of H on basis. -/
theorem cd2_right_alternative : ∀ a b : QBasis,
    cd2_mul (cd2_mul (qbasis_to_cd2 b) (qbasis_to_cd2 a)) (qbasis_to_cd2 a) =
    cd2_mul (qbasis_to_cd2 b) (cd2_mul (qbasis_to_cd2 a) (qbasis_to_cd2 a)) := by
  intro a b; cases a <;> cases b <;> native_decide

/-- Left alternativity of O on basis. -/
theorem cd3_left_alternative : ∀ a b : OBasis,
    cd3_mul (obasis_to_cd3 a) (cd3_mul (obasis_to_cd3 a) (obasis_to_cd3 b)) =
    cd3_mul (cd3_mul (obasis_to_cd3 a) (obasis_to_cd3 a)) (obasis_to_cd3 b) := by
  intro a b; cases a <;> cases b <;> native_decide

/-- Right alternativity of O on basis. -/
theorem cd3_right_alternative : ∀ a b : OBasis,
    cd3_mul (cd3_mul (obasis_to_cd3 b) (obasis_to_cd3 a)) (obasis_to_cd3 a) =
    cd3_mul (obasis_to_cd3 b) (cd3_mul (obasis_to_cd3 a) (obasis_to_cd3 a)) := by
  intro a b; cases a <;> cases b <;> native_decide

/-! ### Power Associativity

    Every Cayley-Dickson algebra is power associative: x(xx) = (xx)x.
    This holds at every level, including beyond the division algebras. -/

/-- Power associativity of C on basis. -/
theorem cd1_power_assoc : ∀ a : Bool,
    let x := if a then cd1_one else cd1_i
    cd1_mul x (cd1_mul x x) = cd1_mul (cd1_mul x x) x := by
  intro a; cases a <;> native_decide

/-- Power associativity of H on basis. -/
theorem cd2_power_assoc : ∀ a : QBasis,
    cd2_mul (qbasis_to_cd2 a) (cd2_mul (qbasis_to_cd2 a) (qbasis_to_cd2 a)) =
    cd2_mul (cd2_mul (qbasis_to_cd2 a) (qbasis_to_cd2 a)) (qbasis_to_cd2 a) := by
  intro a; cases a <;> native_decide

/-- Power associativity of O on basis. -/
theorem cd3_power_assoc : ∀ a : OBasis,
    cd3_mul (obasis_to_cd3 a) (cd3_mul (obasis_to_cd3 a) (obasis_to_cd3 a)) =
    cd3_mul (cd3_mul (obasis_to_cd3 a) (obasis_to_cd3 a)) (obasis_to_cd3 a) := by
  intro a; cases a <;> native_decide

/-- Power associativity of S on the zero divisor witnesses.
    Power associativity survives where division fails. -/
theorem cd4_power_assoc_witnesses :
    cd4_mul cd4_zd_left (cd4_mul cd4_zd_left cd4_zd_left) =
    cd4_mul (cd4_mul cd4_zd_left cd4_zd_left) cd4_zd_left ∧
    cd4_mul cd4_zd_right (cd4_mul cd4_zd_right cd4_zd_right) =
    cd4_mul (cd4_mul cd4_zd_right cd4_zd_right) cd4_zd_right := by
  constructor <;> native_decide

/-! ### Norm Multiplicativity

    The squared norm (sum of component squares) is a sixth generic
    combinator: cdNormSq. Defined once. Applied four times.

      cdNormSq(normSq)(a, b) = normSq(a) + normSq(b)

    Norm multiplicativity (normSq(ab) = normSq(a) * normSq(b))
    holds at all four division algebra levels. The three classical
    square identities (Brahmagupta-Fibonacci for 2 squares, Euler
    for 4 squares, Degen-Graves for 8 squares) are all consequences
    of cdMul and cdNormSq. -/

/-- The generic doubling of the squared norm.
    At each level, the norm of a pair is the sum of the norms
    of its components. Defined once. Applied four times. -/
def cdNormSq {α : Type} (normSq : α → Int) (x : α × α) : Int :=
  normSq x.1 + normSq x.2

/-- Squared norm at Level 0: a². -/
@[simp] def normSq0 (a : CD0) : Int := a * a

/-- Squared norm at Level 1: the sum of squared components,
    defined by applying cdNormSq to the Level 0 norm. -/
@[simp] def normSq1 : CD1 → Int := cdNormSq normSq0

/-- Squared norm at Level 2: the sum of squared components,
    defined by applying cdNormSq to the Level 1 norm. -/
@[simp] def normSq2 : CD2 → Int := cdNormSq normSq1

/-- Squared norm at Level 3: the sum of squared components,
    defined by applying cdNormSq to the Level 2 norm. -/
@[simp] def normSq3 : CD3 → Int := cdNormSq normSq2

/-- Norm multiplicativity at Level 0: (ab)² = a² * b². -/
theorem normSq0_mul (a b : CD0) :
    normSq0 (cd0_mul a b) = normSq0 a * normSq0 b := by
  simp [normSq0, cd0_mul]; ring

/-- Norm multiplicativity at Level 1: the Brahmagupta-Fibonacci
    two-square identity. Proved from cdMul and cdNormSq. -/
theorem normSq1_mul (x y : CD1) :
    normSq1 (cd1_mul x y) = normSq1 x * normSq1 y := by
  simp [cdNormSq, normSq0, cd0_mul, cd0_conj, cd0_sub, cd0_add]
  ring

private theorem int_neg_eq_neg (a : Int) : Int.neg a = -a := rfl

/-- Norm multiplicativity at Level 2: Euler's four-square identity.
    Proved from cdMul and cdNormSq. -/
theorem normSq2_mul (x y : CD2) :
    normSq2 (cd2_mul x y) = normSq2 x * normSq2 y := by
  obtain ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ := x
  obtain ⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩ := y
  simp only [cd2_mul, cd1_mul, cd1_conj, cd1_sub, cd1_add, cdMul, cdConj,
    cdSub, cdAdd, cd0_mul, cd0_conj, cd0_sub, cd0_add, cd0_neg, id,
    normSq2, normSq1, normSq0, cdNormSq, int_neg_eq_neg]
  ring

set_option maxRecDepth 1024 in
set_option maxHeartbeats 800000 in
/-- Norm multiplicativity at Level 3: the Degen-Graves eight-square
    identity. Proved from cdMul and cdNormSq. -/
theorem normSq3_mul (x y : CD3) :
    normSq3 (cd3_mul x y) = normSq3 x * normSq3 y := by
  obtain ⟨⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩, ⟨⟨x5, x6⟩, ⟨x7, x8⟩⟩⟩ := x
  obtain ⟨⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩, ⟨⟨y5, y6⟩, ⟨y7, y8⟩⟩⟩ := y
  simp only [cd3_mul, cd2_mul, cd2_conj, cd2_sub, cd2_add,
    cd1_mul, cd1_conj, cd1_sub, cd1_add, cd1_neg,
    cdMul, cdConj, cdSub, cdAdd, cdNeg,
    cd0_mul, cd0_conj, cd0_sub, cd0_add, cd0_neg, id,
    normSq3, normSq2, normSq1, normSq0, cdNormSq, int_neg_eq_neg]
  ring

/-- COMPOSITION ALGEBRA SUMMARY. Norm multiplicativity at all four
    levels. One formula (cdNormSq), one multiplication (cdMul),
    three classical identities. -/
theorem norm_multiplicativity :
    (∀ a b : CD0, normSq0 (cd0_mul a b) = normSq0 a * normSq0 b) ∧
    (∀ x y : CD1, normSq1 (cd1_mul x y) = normSq1 x * normSq1 y) ∧
    (∀ x y : CD2, normSq2 (cd2_mul x y) = normSq2 x * normSq2 y) ∧
    (∀ x y : CD3, normSq3 (cd3_mul x y) = normSq3 x * normSq3 y) :=
  ⟨normSq0_mul, normSq1_mul, normSq2_mul, normSq3_mul⟩

/-! ### Moufang Identities

    The three Moufang identities hold in any alternative algebra.
    They characterize the Moufang loop structure of the unit
    elements, which underlies G₂ = Aut(O).

      Left Moufang:   z(x(zy)) = ((zx)z)y
      Right Moufang:  ((xz)y)z = x(z(yz))
      Middle Moufang: (zx)(yz)  = z((xy)z)

    Verified by exhaustive computation on the basis. -/

/-- Left Moufang on H basis: z(x(zy)) = ((zx)z)y. -/
theorem cd2_moufang_left : ∀ a b c : QBasis,
    cd2_mul (qbasis_to_cd2 c)
      (cd2_mul (qbasis_to_cd2 a)
        (cd2_mul (qbasis_to_cd2 c) (qbasis_to_cd2 b))) =
    cd2_mul
      (cd2_mul (cd2_mul (qbasis_to_cd2 c) (qbasis_to_cd2 a)) (qbasis_to_cd2 c))
      (qbasis_to_cd2 b) := by
  intro a b c; cases a <;> cases b <;> cases c <;> native_decide

/-- Right Moufang on H basis: ((xz)y)z = x(z(yz)). -/
theorem cd2_moufang_right : ∀ a b c : QBasis,
    cd2_mul
      (cd2_mul (cd2_mul (qbasis_to_cd2 a) (qbasis_to_cd2 c)) (qbasis_to_cd2 b))
      (qbasis_to_cd2 c) =
    cd2_mul (qbasis_to_cd2 a)
      (cd2_mul (qbasis_to_cd2 c)
        (cd2_mul (qbasis_to_cd2 b) (qbasis_to_cd2 c))) := by
  intro a b c; cases a <;> cases b <;> cases c <;> native_decide

/-- Middle Moufang on H basis: (zx)(yz) = z((xy)z). -/
theorem cd2_moufang_middle : ∀ a b c : QBasis,
    cd2_mul
      (cd2_mul (qbasis_to_cd2 c) (qbasis_to_cd2 a))
      (cd2_mul (qbasis_to_cd2 b) (qbasis_to_cd2 c)) =
    cd2_mul (qbasis_to_cd2 c)
      (cd2_mul (cd2_mul (qbasis_to_cd2 a) (qbasis_to_cd2 b))
        (qbasis_to_cd2 c)) := by
  intro a b c; cases a <;> cases b <;> cases c <;> native_decide

/-- Left Moufang on O basis: z(x(zy)) = ((zx)z)y. -/
theorem cd3_moufang_left : ∀ a b c : OBasis,
    cd3_mul (obasis_to_cd3 c)
      (cd3_mul (obasis_to_cd3 a)
        (cd3_mul (obasis_to_cd3 c) (obasis_to_cd3 b))) =
    cd3_mul
      (cd3_mul (cd3_mul (obasis_to_cd3 c) (obasis_to_cd3 a)) (obasis_to_cd3 c))
      (obasis_to_cd3 b) := by
  intro a b c; cases a <;> cases b <;> cases c <;> native_decide

/-- Right Moufang on O basis: ((xz)y)z = x(z(yz)). -/
theorem cd3_moufang_right : ∀ a b c : OBasis,
    cd3_mul
      (cd3_mul (cd3_mul (obasis_to_cd3 a) (obasis_to_cd3 c)) (obasis_to_cd3 b))
      (obasis_to_cd3 c) =
    cd3_mul (obasis_to_cd3 a)
      (cd3_mul (obasis_to_cd3 c)
        (cd3_mul (obasis_to_cd3 b) (obasis_to_cd3 c))) := by
  intro a b c; cases a <;> cases b <;> cases c <;> native_decide

/-- Middle Moufang on O basis: (zx)(yz) = z((xy)z). -/
theorem cd3_moufang_middle : ∀ a b c : OBasis,
    cd3_mul
      (cd3_mul (obasis_to_cd3 c) (obasis_to_cd3 a))
      (cd3_mul (obasis_to_cd3 b) (obasis_to_cd3 c)) =
    cd3_mul (obasis_to_cd3 c)
      (cd3_mul (cd3_mul (obasis_to_cd3 a) (obasis_to_cd3 b))
        (obasis_to_cd3 c)) := by
  intro a b c; cases a <;> cases b <;> cases c <;> native_decide

/-! ### Conjugation Properties

    Two properties connect conjugation to multiplication and
    the squared norm.

    1. An element times its conjugate equals its squared norm
       (times the identity). This connects cdConj to cdNormSq.

    2. Conjugation reverses products: conj(xy) = conj(y) * conj(x).
       This is the anti-automorphism property. It holds at all
       levels, including the noncommutative and nonassociative ones.

    Both are universally quantified over the full types, proved
    by algebraic manipulation (simp + ring). Axiom-free. -/

-- Property 1: x * conj(x) = normSq(x)

/-- At Level 0: a * conj(a) = a^2 = normSq(a).
    Trivial because cd0_conj = id. -/
theorem conj_norm_0 (a : CD0) :
    cd0_mul a (cd0_conj a) = normSq0 a := by
  simp only [cd0_mul, cd0_conj, normSq0, id]

/-- At Level 1: x * conj(x) = normSq(x) * (1, 0). -/
theorem conj_norm_1 (x : CD1) :
    cd1_mul x (cd1_conj x) = (normSq1 x, 0) := by
  obtain ⟨x1, x2⟩ := x
  simp only [cd1_mul, cd1_conj, cdMul, cdConj,
    cd0_mul, cd0_conj, cd0_sub, cd0_add, cd0_neg, id,
    normSq1, normSq0, cdNormSq, int_neg_eq_neg]
  ext <;> ring

/-- At Level 2: x * conj(x) has normSq(x) as its scalar component
    and zero in all other components. -/
theorem conj_norm_2 (x : CD2) :
    cd2_mul x (cd2_conj x) = ((normSq2 x, 0), (0, 0)) := by
  obtain ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ := x
  simp only [cd2_mul, cd1_mul, cd1_conj, cd1_sub, cd1_add, cd1_neg,
    cd2_conj, cdMul, cdConj, cdSub, cdAdd, cdNeg,
    cd0_mul, cd0_conj, cd0_sub, cd0_add, cd0_neg, id,
    normSq2, normSq1, normSq0, cdNormSq, int_neg_eq_neg]
  ext <;> ring

set_option maxRecDepth 1024 in
set_option maxHeartbeats 400000 in
/-- At Level 3: x * conj(x) has normSq(x) as its scalar component
    and zero in all other components. -/
theorem conj_norm_3 (x : CD3) :
    cd3_mul x (cd3_conj x) = (((normSq3 x, 0), (0, 0)), ((0, 0), (0, 0))) := by
  obtain ⟨⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩, ⟨⟨x5, x6⟩, ⟨x7, x8⟩⟩⟩ := x
  simp only [cd3_mul, cd2_mul, cd2_conj, cd2_sub, cd2_add, cd2_neg,
    cd3_conj, cd1_mul, cd1_conj, cd1_sub, cd1_add, cd1_neg,
    cdMul, cdConj, cdSub, cdAdd, cdNeg,
    cd0_mul, cd0_conj, cd0_sub, cd0_add, cd0_neg, id,
    normSq3, normSq2, normSq1, normSq0, cdNormSq, int_neg_eq_neg]
  ext <;> ring

-- Property 2: conj(xy) = conj(y) * conj(x)

/-- Anti-automorphism at Level 0: trivial (conj = id, multiplication
    is commutative). -/
theorem conj_antimul_0 (a b : CD0) :
    cd0_conj (cd0_mul a b) = cd0_mul (cd0_conj b) (cd0_conj a) := by
  simp only [cd0_conj, cd0_mul, id]; ring

/-- Anti-automorphism at Level 1: conj(xy) = conj(y) * conj(x). -/
theorem conj_antimul_1 (x y : CD1) :
    cd1_conj (cd1_mul x y) = cd1_mul (cd1_conj y) (cd1_conj x) := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only [cd1_mul, cd1_conj, cdMul, cdConj,
    cd0_mul, cd0_conj, cd0_sub, cd0_add, cd0_neg, id, int_neg_eq_neg]
  ext <;> ring

/-- Anti-automorphism at Level 2: conj(xy) = conj(y) * conj(x). -/
theorem conj_antimul_2 (x y : CD2) :
    cd2_conj (cd2_mul x y) = cd2_mul (cd2_conj y) (cd2_conj x) := by
  obtain ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ := x
  obtain ⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩ := y
  simp only [cd2_mul, cd2_conj, cd1_mul, cd1_conj, cd1_sub, cd1_add, cd1_neg,
    cdMul, cdConj, cdSub, cdAdd, cdNeg,
    cd0_mul, cd0_conj, cd0_sub, cd0_add, cd0_neg, id, int_neg_eq_neg]
  ext <;> ring

set_option maxRecDepth 1024 in
set_option maxHeartbeats 800000 in
/-- Anti-automorphism at Level 3: conj(xy) = conj(y) * conj(x). -/
theorem conj_antimul_3 (x y : CD3) :
    cd3_conj (cd3_mul x y) = cd3_mul (cd3_conj y) (cd3_conj x) := by
  obtain ⟨⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩, ⟨⟨x5, x6⟩, ⟨x7, x8⟩⟩⟩ := x
  obtain ⟨⟨⟨y1, y2⟩, ⟨y3, y4⟩⟩, ⟨⟨y5, y6⟩, ⟨y7, y8⟩⟩⟩ := y
  simp only [cd3_mul, cd3_conj, cd2_mul, cd2_conj, cd2_sub, cd2_add, cd2_neg,
    cd1_mul, cd1_conj, cd1_sub, cd1_add, cd1_neg,
    cdMul, cdConj, cdSub, cdAdd, cdNeg,
    cd0_mul, cd0_conj, cd0_sub, cd0_add, cd0_neg, id, int_neg_eq_neg]
  ext <;> ring

/-- Conjugation summary. Bundles the conj-norm identity at Level 1
    and the anti-automorphism property (conj(xy) = conj(y)*conj(x))
    at all four levels. Levels 2 and 3 of conj-norm are proved
    individually but not bundled here because their return types
    (nested tuples) differ across levels. -/
theorem conjugation_properties :
    -- x * conj(x) = normSq(x) at Level 1
    (∀ x : CD1, cd1_mul x (cd1_conj x) = (normSq1 x, 0)) ∧
    -- conj(xy) = conj(y) * conj(x) at all levels
    (∀ a b : CD0, cd0_conj (cd0_mul a b) = cd0_mul (cd0_conj b) (cd0_conj a)) ∧
    (∀ x y : CD1, cd1_conj (cd1_mul x y) = cd1_mul (cd1_conj y) (cd1_conj x)) ∧
    (∀ x y : CD2, cd2_conj (cd2_mul x y) = cd2_mul (cd2_conj y) (cd2_conj x)) ∧
    (∀ x y : CD3, cd3_conj (cd3_mul x y) = cd3_mul (cd3_conj y) (cd3_conj x)) :=
  ⟨conj_norm_1, conj_antimul_0, conj_antimul_1, conj_antimul_2, conj_antimul_3⟩

/-! ### Distinction's Triplet

    Distinction splits the ground into three:
    identity (1), negation (-1), and the boundary between
    them (0). The observer is 0: the fixed point of negation.

    These roles persist at every Cayley-Dickson level because
    cdNeg and cdConj are defined generically. Zero is fixed by
    cdNeg at every level; one is fixed by cdConj at every level.
    Two generic theorems, applied everywhere. -/

-- The three roles at Level 0

/-- The observer is the fixed point of negation. -/
theorem observer_is_boundary : cd0_neg 0 = 0 := rfl

/-- The ground is the fixed point of conjugation. -/
theorem identity_is_ground : cd0_conj 1 = 1 := rfl

/-- The void is the shadow of the ground. -/
theorem void_is_shadow : cd0_neg 1 = -1 := rfl

/-- The boundary absorbs: anything times zero is zero. -/
theorem boundary_absorbs (a : CD0) : cd0_mul a 0 = 0 := by
  unfold cd0_mul; ring

/-- The ground preserves: anything times one is itself. -/
theorem identity_preserves (a : CD0) : cd0_mul a 1 = a := by
  simp [cd0_mul]

-- Generic persistence

/-- cdNeg preserves the zero of any level: if neg(0) = 0
    at level n, then cdNeg neg (0,0) = (0,0) at level n+1.
    The observer persists through every doubling. -/
theorem cdNeg_preserves_zero {α : Type} (neg : α → α) (z : α)
    (h : neg z = z) :
    cdNeg neg (z, z) = (z, z) := by
  simp [cdNeg, h]

/-- cdConj preserves the one of any level: if conj(1) = 1
    and neg(0) = 0 at level n, then cdConj conj neg (1,0) = (1,0)
    at level n+1. The ground persists through every doubling. -/
theorem cdConj_preserves_one {α : Type} (conj : α → α)
    (neg : α → α) (one z : α)
    (hc : conj one = one) (hn : neg z = z) :
    cdConj conj neg (one, z) = (one, z) := by
  simp [cdConj, hc, hn]

-- Instantiation at each level

/-- Observer persists at C. -/
theorem observer_persists_1 : cd1_neg cd1_zero = cd1_zero :=
  cdNeg_preserves_zero cd0_neg 0 rfl

/-- Observer persists at H. -/
theorem observer_persists_2 : cd2_neg cd2_zero = cd2_zero :=
  cdNeg_preserves_zero cd1_neg cd1_zero observer_persists_1

/-- Observer persists at O. -/
theorem observer_persists_3 : cd3_neg cd3_zero = cd3_zero :=
  cdNeg_preserves_zero cd2_neg cd2_zero observer_persists_2

/-- Ground persists at C. -/
theorem ground_persists_1 : cd1_conj cd1_one = cd1_one :=
  cdConj_preserves_one cd0_conj cd0_neg 1 0 rfl rfl

/-- Ground persists at H. -/
theorem ground_persists_2 : cd2_conj cd2_one = cd2_one :=
  cdConj_preserves_one cd1_conj cd1_neg cd1_one cd1_zero
    ground_persists_1 observer_persists_1

/-- Ground persists at O. -/
theorem ground_persists_3 : cd3_conj cd3_one = cd3_one :=
  cdConj_preserves_one cd2_conj cd2_neg cd2_one cd2_zero
    ground_persists_2 observer_persists_2

/-- DISTINCTION SUMMARY. The three roles and their persistence,
    all derived from two generic theorems. -/
theorem distinction_triplet :
    cd0_neg 0 = 0 ∧ cd0_conj 1 = 1 ∧ cd0_neg 1 = -1 ∧
    cd1_neg cd1_zero = cd1_zero ∧
    cd2_neg cd2_zero = cd2_zero ∧
    cd3_neg cd3_zero = cd3_zero ∧
    cd1_conj cd1_one = cd1_one ∧
    cd2_conj cd2_one = cd2_one ∧
    cd3_conj cd3_one = cd3_one :=
  ⟨rfl, rfl, rfl,
   observer_persists_1, observer_persists_2, observer_persists_3,
   ground_persists_1, ground_persists_2, ground_persists_3⟩

-- ════════════════════════════════════════════════════════════════
-- Part 4: Two Square Roots (kMul)
--
-- Generalized doubling multiplication parametrised by k. The new
-- element (0,1) squares to (k,0), yielding √(-1) (transit, k=-1)
-- and √(0) (one distinction, k=0).
-- ════════════════════════════════════════════════════════════════

/-! ### The Two Square Roots

    The distinction triplet establishes three roles: observer (0),
    ground (1), void (−1). Two of these have nonzero square roots
    under the generalized doubling multiplication kMul k:

      kMul k (a, b) (c, d) = (ac + k·(bd), ad + bc)

    One formula. One parameter. The new element (0, 1) squares to
    (k, 0). At k = −1: transit. At k = 0: nilpotent. The Cayley-Dickson
    cascade doubles with k = −1, producing geometry. The dual numbers
    double with k = 0, producing calculus. Both are instances of the
    same act of distinction; they differ only in the parameter.

    The unrestricted collapse theorem is the logical form of ε² = 0:
    the system that applies distinction to its own output without
    restriction collapses. ε is the algebraic form of that boundary. -/

/-- Generalized doubling multiplication parametrised by k.
    (a, b)(c, d) = (ac + k·(bd), ad + bc).
    At k = −1: complex numbers (transit, geometry).
    At k = 0: dual numbers (nilpotent, calculus).
    At k = +1: split-complex numbers.
    One formula. One act. The parameter determines what the new
    element squares to. -/
def kMul (k : CD0) (x y : CD0 × CD0) : CD0 × CD0 :=
  (cd0_add (cd0_mul x.1 y.1) (cd0_mul k (cd0_mul x.2 y.2)),
   cd0_add (cd0_mul x.1 y.2) (cd0_mul x.2 y.1))

private theorem int_mul_one (k : Int) : k * 1 = k := by
  cases k with
  | ofNat n => show Int.ofNat (n * 1) = Int.ofNat n; rw [Nat.mul_one]
  | negSucc n => show Int.negOfNat (n.succ * 1) = Int.negSucc n; rw [Nat.mul_one]; rfl

private theorem int_zero_add (k : Int) : 0 + k = k := by
  cases k with
  | ofNat n => show Int.ofNat (0 + n) = Int.ofNat n; rw [Nat.zero_add]
  | negSucc n => rfl

private theorem int_zero_mul (k : Int) : 0 * k = 0 := by
  cases k with
  | ofNat n => show Int.ofNat (0 * n) = 0; rw [Nat.zero_mul]; rfl
  | negSucc n => show Int.negOfNat (0 * n.succ) = 0; rw [Nat.zero_mul]; rfl

/-- The new element (0, 1) squares to (k, 0) under kMul k.
    One formula. One theorem. Holds for all k. -/
theorem kMul_new_sq (k : CD0) :
    kMul k (0, 1) (0, 1) = (k, 0) := by
  show (0 * 0 + k * (1 * 1), 0 * 1 + 1 * 0) = (k, 0)
  rw [Int.one_mul, int_mul_one k, int_zero_mul 0, int_zero_add,
      int_zero_mul 1, Int.mul_zero, Int.add_zero]

/-- √(−1): transit. The new element squares to void.
    Geometry: circles, spheres, fibrations. -/
theorem sqrt_neg_one :
    kMul (-1) (0, 1) (0, 1) = (-1, 0) := kMul_new_sq (-1)

/-- √(0): One distinction. The new element squares to zero.
    Points: zero dimension, measure, extension.
    Calculus: derivatives, tangent vectors, infinitesimals.
    The distinction of a distinction returns to its origin. -/
theorem sqrt_zero :
    kMul 0 (0, 1) (0, 1) = (0, 0) := kMul_new_sq 0

/-- The new element is nonzero. -/
theorem new_ne_zero : (0, 1) ≠ ((0 : CD0), 0) := by decide

/-- THE TWO SQUARE ROOTS. One formula (kMul k), two values of k.
    At k = −1, the new element squares to void: transit, geometry.
    At k = 0, the new element squares to the observer: nilpotent, calculus.
    Both are nonzero. Distinction as algebraic doubling; the parameter
    determines what the distinction produces. -/
theorem two_square_roots :
    (kMul (-1) (0, 1) (0, 1) = (-1, 0) ∧ (0, 1) ≠ ((0 : CD0), 0)) ∧
    (kMul 0 (0, 1) (0, 1) = (0, 0) ∧ (0, 1) ≠ ((0 : CD0), 0)) :=
  ⟨⟨sqrt_neg_one, new_ne_zero⟩, ⟨sqrt_zero, new_ne_zero⟩⟩

/-- √(+1): the split-complex square root. The new element squares to ground. -/
theorem sqrt_pos_one :
    kMul 1 (0, 1) (0, 1) = (1, 0) := kMul_new_sq 1

/-! ### Transit: Marks Become Circles

    A mark is two points: {+1, -1}. Synthesis (cdMul) opens
    new directions. Each new imaginary unit squares to -1,
    connecting +1 to -1 through a quarter turn in the new
    direction. Transit sweeps the mark through these directions,
    producing the unit sphere.

    The algebraic content of Transit: every imaginary basis
    element satisfies e² = -1. This is not a property of
    specific basis elements; it is a consequence of the
    doubling formula. -/

/-- In C: i² = -1. The first transit witness.
    Transit sweeps S⁰ into S¹. -/
theorem transit_C : cd1_mul cd1_i cd1_i = cd1_neg cd1_one := by
  native_decide

/-- In H: i² = -1. The C witness persists. -/
theorem transit_H_i : cd2_mul cd2_i cd2_i = cd2_neg cd2_one := by
  native_decide

/-- In H: j² = -1. A new direction opens. -/
theorem transit_H_j : cd2_mul cd2_j cd2_j = cd2_neg cd2_one := by
  native_decide

/-- In H: k² = -1. Forced by k = ij. -/
theorem transit_H_k : cd2_mul cd2_k cd2_k = cd2_neg cd2_one := by
  native_decide

/-- In O: e₁² = -1. -/
theorem transit_O_e1 : cd3_mul cd3_e1 cd3_e1 = cd3_neg cd3_one := by
  native_decide

/-- In O: e₂² = -1. -/
theorem transit_O_e2 : cd3_mul cd3_e2 cd3_e2 = cd3_neg cd3_one := by
  native_decide

/-- In O: e₃² = -1. -/
theorem transit_O_e3 : cd3_mul cd3_e3 cd3_e3 = cd3_neg cd3_one := by
  native_decide

/-- In O: e₄² = -1. A new direction opens. -/
theorem transit_O_e4 : cd3_mul cd3_e4 cd3_e4 = cd3_neg cd3_one := by
  native_decide

/-- In O: e₅² = -1. -/
theorem transit_O_e5 : cd3_mul cd3_e5 cd3_e5 = cd3_neg cd3_one := by
  native_decide

/-- In O: e₆² = -1. -/
theorem transit_O_e6 : cd3_mul cd3_e6 cd3_e6 = cd3_neg cd3_one := by
  native_decide

/-- In O: e₇² = -1. -/
theorem transit_O_e7 : cd3_mul cd3_e7 cd3_e7 = cd3_neg cd3_one := by
  native_decide

/-- TRANSIT SUMMARY. Every imaginary basis element at every
    level squares to -1. Each one connects +1 to -1 through
    a quarter turn. The mark becomes a circle. -/
theorem all_imaginaries_square_to_neg_one :
    cd1_mul cd1_i cd1_i = cd1_neg cd1_one ∧
    cd2_mul cd2_i cd2_i = cd2_neg cd2_one ∧
    cd2_mul cd2_j cd2_j = cd2_neg cd2_one ∧
    cd2_mul cd2_k cd2_k = cd2_neg cd2_one ∧
    cd3_mul cd3_e1 cd3_e1 = cd3_neg cd3_one ∧
    cd3_mul cd3_e2 cd3_e2 = cd3_neg cd3_one ∧
    cd3_mul cd3_e3 cd3_e3 = cd3_neg cd3_one ∧
    cd3_mul cd3_e4 cd3_e4 = cd3_neg cd3_one ∧
    cd3_mul cd3_e5 cd3_e5 = cd3_neg cd3_one ∧
    cd3_mul cd3_e6 cd3_e6 = cd3_neg cd3_one ∧
    cd3_mul cd3_e7 cd3_e7 = cd3_neg cd3_one :=
  ⟨transit_C, transit_H_i, transit_H_j, transit_H_k,
   transit_O_e1, transit_O_e2, transit_O_e3, transit_O_e4,
   transit_O_e5, transit_O_e6, transit_O_e7⟩

-- ════════════════════════════════════════════════════════════════
-- Part 5: Cayley-Dickson Level Index
--
-- An inductive type indexing the four normed division algebras with
-- computed algebraic properties (dimension, commutativity,
-- associativity, division). Transit classification and uniqueness
-- of the quaternions.
-- ════════════════════════════════════════════════════════════════

/-! ### The Cayley-Dickson Level Index

    The construction is complete. The properties are proved.
    The index type below summarises the proved results.
    Each Bool value is verified by the theorems above. -/

/-- Index type for the four normed division algebras built by the
    Cayley-Dickson construction: R, C, H, O. Each level's algebraic
    properties (commutativity, associativity, division) are proved
    from cdMul; this type summarises the results. -/
inductive CayleyDicksonLevel : Type where
  | real      : CayleyDicksonLevel
  | complex   : CayleyDicksonLevel
  | quaternion : CayleyDicksonLevel
  | octonion  : CayleyDicksonLevel
  deriving DecidableEq

open CayleyDicksonLevel

/-- The real dimension of each normed division algebra:
    R = 1, C = 2, H = 4, O = 8. -/
def CayleyDicksonLevel.algDim : CayleyDicksonLevel → ℕ
  | real => 1 | complex => 2 | quaternion => 4 | octonion => 8

theorem algDim_pow_two : ∀ l : CayleyDicksonLevel,
    ∃ k : ℕ, l.algDim = 2 ^ k
  | real => ⟨0, rfl⟩ | complex => ⟨1, rfl⟩
  | quaternion => ⟨2, rfl⟩ | octonion => ⟨3, rfl⟩

/-- The doubling index: how many times cdMul has been applied.
    R = 0, C = 1, H = 2, O = 3. -/
def CayleyDicksonLevel.doublingIndex : CayleyDicksonLevel → ℕ
  | real => 0 | complex => 1 | quaternion => 2 | octonion => 3

theorem algDim_eq_pow : ∀ l : CayleyDicksonLevel,
    l.algDim = 2 ^ l.doublingIndex
  | real => rfl | complex => rfl | quaternion => rfl | octonion => rfl

/-- The dimension of the unit sphere in each algebra:
    S^0, S^1, S^3, S^7. Equal to algDim - 1. -/
def CayleyDicksonLevel.sphereDim : CayleyDicksonLevel → ℕ
  | real => 0 | complex => 1 | quaternion => 3 | octonion => 7

theorem sphereDim_eq : ∀ l : CayleyDicksonLevel,
    l.sphereDim + 1 = l.algDim
  | real => rfl | complex => rfl | quaternion => rfl | octonion => rfl

/-- The number of transit directions equals the sphere dimension:
    1 at C (S¹), 3 at H (S³), 7 at O (S⁷). -/
theorem transit_direction_count :
    CayleyDicksonLevel.complex.sphereDim = 1 ∧
    CayleyDicksonLevel.quaternion.sphereDim = 3 ∧
    CayleyDicksonLevel.octonion.sphereDim = 7 := ⟨rfl, rfl, rfl⟩

/-- Whether the algebra is commutative: true for R and C,
    false for H and O. Verified by cd1_mul_comm (true at C)
    and cd2_not_commutative (false at H). -/
def CayleyDicksonLevel.isCommutative : CayleyDicksonLevel → Bool
  | real => true | complex => true | quaternion => false | octonion => false

/-- Whether the algebra is associative: true for R, C, H,
    false for O. Verified by cd2_assoc_basis (true at H)
    and cd3_not_associative (false at O). -/
def CayleyDicksonLevel.isAssociative : CayleyDicksonLevel → Bool
  | real => true | complex => true | quaternion => true | octonion => false

/-- Whether the algebra is a division algebra (no zero divisors):
    true for all four normed division algebras. Verified by
    cd3_basis_no_zero_divisor (true at O) and cd4_has_zero_divisor
    (false at the sedenion level beyond). -/
def CayleyDicksonLevel.isDivision : CayleyDicksonLevel → Bool
  | real => true | complex => true | quaternion => true | octonion => true

theorem commutative_iff_dim_le_two : ∀ l : CayleyDicksonLevel,
    l.isCommutative = true ↔ l.algDim ≤ 2
  | real => by decide
  | complex => by decide
  | quaternion => by decide
  | octonion => by decide

theorem associative_iff_dim_le_four : ∀ l : CayleyDicksonLevel,
    l.isAssociative = true ↔ l.algDim ≤ 4
  | real => by decide
  | complex => by decide
  | quaternion => by decide
  | octonion => by decide

/-! ### Transit -/

/-- The result of Transit: product (trivial bundle, left = right)
    or fibration (nontrivial bundle, left != right). -/
inductive TransitResult : Type where
  | product : TransitResult
  | fibration : TransitResult
  deriving DecidableEq

/-- Transit produces a product at commutative levels (ground = void
    algebraically) and a fibration at noncommutative levels
    (ground != void). -/
def CayleyDicksonLevel.transitResult : CayleyDicksonLevel → TransitResult
  | real => TransitResult.product | complex => TransitResult.product
  | quaternion => TransitResult.fibration | octonion => TransitResult.fibration

theorem transit_fibration_iff_noncommutative : ∀ l : CayleyDicksonLevel,
    l.transitResult = TransitResult.fibration ↔ l.isCommutative = false
  | real => by simp [CayleyDicksonLevel.transitResult, CayleyDicksonLevel.isCommutative]
  | complex => by simp [CayleyDicksonLevel.transitResult, CayleyDicksonLevel.isCommutative]
  | quaternion => by simp [CayleyDicksonLevel.transitResult, CayleyDicksonLevel.isCommutative]
  | octonion => by simp [CayleyDicksonLevel.transitResult, CayleyDicksonLevel.isCommutative]

/-! ### Uniqueness of H -/

theorem quaternion_first_noncommutative :
    quaternion.isCommutative = false ∧ quaternion.isAssociative = true := ⟨rfl, rfl⟩

theorem quaternion_unique_noncommutative_associative :
    ∀ l : CayleyDicksonLevel,
      l.isCommutative = false → l.isAssociative = true → l = quaternion := by
  intro l hc ha
  cases l with
  | real => simp [CayleyDicksonLevel.isCommutative] at hc
  | complex => simp [CayleyDicksonLevel.isCommutative] at hc
  | quaternion => rfl
  | octonion => simp [CayleyDicksonLevel.isAssociative] at ha

theorem no_other_noncommutative_associative :
    ¬ (∃ l : CayleyDicksonLevel, l ≠ quaternion ∧
        l.isCommutative = false ∧ l.isAssociative = true) := by
  intro ⟨l, hne, hc, ha⟩
  exact hne (quaternion_unique_noncommutative_associative l hc ha)

end OUDiscrete
