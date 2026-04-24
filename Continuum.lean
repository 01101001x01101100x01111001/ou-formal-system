/-
  Continuum.lean — The diamond complete: observer, membrane, and continuum

  Formalizes the 3-1-3 distribution of the {Ø,U} formal system and
  the observer categoricity theorem.

  ═══════════════════════════════════════════════════════════════
  ACROSS THE MEMBRANE (the continuum — classical, completed infinities)
    Irreducible axioms (fields of ContinuumAcross):
      • Totality   = ZFC Power Set
      • Closure    = ZFC Replacement
      • Flattening = ZFC Union
    Bridge axiom (holds on both sides of the membrane):
      • Extensionality
    Embedding constraint (not an axiom of the continuum):
      • embed : ObserverLocus → Collection
      • void_locus + void_empty : the observer provides a void locus
        whose image under the embedding has no members.
        Emptiness crosses the membrane from the observer.
    Derived axioms (theorems, not fields):
      • Null       — immediate from void_empty
      • Separation — from Closure + Flattening + the embedded void
      • Singleton  — from Totality applied to ∅
      • Two-element set — from Totality applied twice
      • Pairing    — from Closure applied to the two-element set

  THE MEMBRANE (the passage — the Axiom of Choice)
    • Lossy binary projection ℝ → List Bool (OUMembrane.project)
    • Non-injective at every finite depth
    • Exact only in the infinite limit (asymptotic_return)

  THE OBSERVER’S SIDE (the observer — constructive, decidable)
    On the observer’s side (structural properties of observation):
      • Identity          = ZFC Extensionality   (observer_identity)
      • Inexhaustibility  = ZFC Infinity         (observer_inexhaustibility)
      • Directionality    = ZFC Regularity        (observer_directionality)
    Across the observer’s boundary (capacities requiring the completed whole):
      • Null, Pairing, Union, Power Set, Separation, Replacement
  ═══════════════════════════════════════════════════════════════

  Irreducible axiom count:
    Observer’s side:  3 (Identity, Inexhaustibility, Directionality)
    Membrane:             1 (Choice = lossy projection)
    Continuum’s side:  3 (Totality, Closure, Flattening)
    Total:  7 irreducible axioms

  Identity (= ZFC Extensionality) is a bridge: it holds on the observer’s
  side (proved about InfObj) and across the membrane (a field of ContinuumAcross).
  Counted once in the total.

  Void is NOT an axiom of the continuum. It is a constraint on the
  embedding from the observer. The observer already has the void — Distinction
  guarantees it. The embedding carries void across the membrane, so the
  continuum inherits emptiness from the observer rather than asserting
  it independently.

  The countermodel (Collection = Unit, Mem = True) satisfies
  {Ext, Totality, Closure, Flattening} but cannot satisfy the
  embedding constraint: any embedded void_locus would need
  ¬Mem x (embed void_locus) for all x, contradicting Mem = True.
  The system exists without void, but it cannot be comprehended.

  The observer’s tree satisfies three ZFC axioms as structural properties
  of observation and encounters six across the membrane. The
  boundaries are proved, not assumed: each is a theorem establishing that
  the observer cannot perform the operation from inside. The six that are
  across the boundary are recovered across the membrane by the ContinuumAcross
  structure.

  The file also hosts the OU.Observer categoricity infrastructure
  (locusAt family, obsMap, bijection proof, and the categoricity theorem
  itself). This infrastructure depends on OUDiscrete.InfObj and the
  Visible relation, which OUFoundation cannot import without pulling in
  Mathlib. The observer categoricity theorem (observer_categoricity)
  proves that every Observer is isomorphic to infModel.

  The observer-side theorems are axiom-free (no propext, Quot.sound, or
  Classical.choice). Theorems crossing the membrane to the continuum use
  Classical logic through ℝ.

  Part 1a: On the Observer’s Side — identity, inexhaustibility, directionality
  Part 1b: Across the Membrane — impossibility witnesses for six ZFC axioms
  Part 2:  The ContinuumAcross Structure
  Part 3:  Derived Axioms (Theorems)
  Part 4:  ZFSet Model (Consistency)
  Part 5:  Crossing Structure
  Part 6:  Re-exported Membrane Theorems
  Part 7:  Distribution Verification
  Part 8:  Observer Categoricity — locusAt/obsMap infrastructure and
           the categoricity theorem (in OU.Observer namespace)
-/
import OUMembrane

open Classical

namespace Continuum

open OUDiscrete OU

/-- Axiom-free version of `List.replicate_succ'` -/
private theorem list_replicate_succ' (a : α) : ∀ (n : Nat),
    List.replicate (n + 1) a = List.replicate n a ++ [a]
  | 0 => rfl
  | n + 1 => congrArg (a :: ·) (list_replicate_succ' a n)

/-- Axiom-free: replicate produces all-same elements -/
private theorem list_replicate_mem {a : α} {b : α} {n : ℕ} (h : b ∈ List.replicate n a) : b = a := by
  induction n with
  | zero => exact absurd h (by intro h; cases h)
  | succ n ih =>
    rw [List.replicate_succ] at h
    cases h with
    | head => rfl
    | tail _ h => exact ih h

-- ════════════════════════════════════════════════════════════════
-- Part 1a: On the Observer's Side
-- ════════════════════════════════════════════════════════════════

/-! ## On the Observer's Side

  Three ZFC axioms hold as structural properties of observation itself.
  These are capacities the observer has from inside:

  • **Identity** (= ZFC Extensionality): The observer identifies.
    Two loci with the same members are the same locus.
  • **Inexhaustibility** (= ZFC Infinity): The observer can always
    observe more. There is no final observation.
  • **Directionality** (= ZFC Regularity): The observer does not unsee.
    Membership has depth at most one; observation is directed. -/

-- ────────────────────────────────────────────────────────────────
-- Identity (= ZFC Extensionality)
-- ────────────────────────────────────────────────────────────────

/-! ### Identity (= ZFC Extensionality)

  **On the observer's side**

  Two loci with the same members are equal. The proof proceeds by
  contrapositive: if two loci have different paths, we exhibit an
  InfObj that is a member of one but not the other, using properties
  of the Visible relation. -/

theorem visible_both_of_neq (p q : List Bool) (hpq : p ≠ q)
    (hpq_vis : Visible p q) (hqp_vis : Visible q p) :
    (∃ s, s ≠ [] ∧ p = q ++ s ∧ ∀ b ∈ s, b = false) ∨
    (∃ s, s ≠ [] ∧ q = p ++ s ∧ ∀ b ∈ s, b = false) := by
  obtain ⟨t₁, ht₁⟩ | ⟨s₁, hs₁⟩ := hpq_vis
  · obtain ⟨t₂, ht₂⟩ | ⟨s₂, hs₂⟩ := hqp_vis
    · exfalso; apply hpq
      subst ht₁
      have h : p ++ [] = p ++ (t₁ ++ t₂) := by
        rw [list_append_nil]; rw [list_append_assoc] at ht₂; exact ht₂
      have h2 := list_append_cancel_left h
      have h3 : t₁ = [] := by cases t₁ with | nil => rfl | cons a as => nomatch h2
      rw [h3, list_append_nil]
    · right
      have heq : t₁ = s₂ := by
        have h2 := hs₂.1; rw [ht₁] at h2; exact list_append_cancel_left h2
      refine ⟨t₁, ?_, ht₁, ?_⟩
      · intro h; apply hpq; rw [ht₁, h, list_append_nil]
      · rw [heq]; exact hs₂.2
  · left
    exact ⟨s₁, fun h => hpq (by rw [hs₁.1, h, list_append_nil]), hs₁⟩

/--
An all-false extension is distinguishable: appending all-false bits
    blocks visibility to a true-child.
-/
theorem visible_false_ext_discriminator (q s : List Bool) (hs : s ≠ [])
    (hf : ∀ b ∈ s, b = false) :
    ¬Visible (q ++ s) (q ++ [true]) := by
  intro hv
  unfold Visible at hv
  rcases hv with ⟨t, ht⟩ | ⟨r, hr, hrf⟩
  · rw [list_append_assoc] at ht
    have h := List.append_cancel_left ht
    match s, hs, hf with
    | b :: bs, _, hf =>
      have hb := hf b (List.Mem.head _)
      cases hb
      exact absurd h (fun h => by cases h)
  · rw [list_append_assoc] at hr
    have h := List.append_cancel_left hr
    have : true ∈ s := h ▸ List.Mem.head _
    have := hf true this
    exact Bool.noConfusion this

/--
ZFC equivalent: Axiom of Extensionality.
Identity is the observer's axiom. The observer identifies.
The act persists across the membrane.

If two distinct paths have the same membership, the all-false extension
    of one blocks a true-child witness visible to the other — contradiction.
-/
private theorem visible_ext_contradiction (p q s : List Bool)
    (hs_ne : s ≠ []) (hs_eq : p = q ++ s) (hs_false : ∀ b ∈ s, b = false)
    (hmem : ∀ x, infMem x (.locus p) ↔ infMem x (.locus q)) : False := by
  have h := hmem (InfObj.mark (q ++ [true]))
  have hq : Visible q (q ++ [true]) := Or.inl ⟨[true], rfl⟩
  have hp := h.mpr hq
  rw [hs_eq] at hp
  exact visible_false_ext_discriminator q s hs_ne hs_false hp

/-- **Identity** (= ZFC Extensionality): Two loci with the same membership are equal. -/
theorem observer_identity :
    ∀ (A B : InfObj), infKind A = .locus → infKind B = .locus →
    (∀ x, infMem x A ↔ infMem x B) → A = B := by
  intros A B hA hB hmem
  obtain ⟨p, rfl⟩ : ∃ p, A = InfObj.locus p := by
    cases A with
    | locus p => exact ⟨p, rfl⟩
    | ground | mark _ | boundary _ => nomatch hA
  obtain ⟨q, rfl⟩ : ∃ q, B = InfObj.locus q := by
    cases B with
    | locus q => exact ⟨q, rfl⟩
    | ground | mark _ | boundary _ => nomatch hB
  by_cases h : p = q
  · exact congrArg _ h
  · have vis_refl_local : ∀ r : List Bool, Visible r r := fun r => Or.inl ⟨[], (list_append_nil r).symm⟩
    have hq_p : Visible q p := (hmem (.mark p)).mp (vis_refl_local p)
    have hp_q : Visible p q := (hmem (.mark q)).mpr (vis_refl_local q)
    rcases visible_both_of_neq p q h hp_q hq_p with ⟨s, hs_ne, hs_eq, hs_false⟩ | ⟨s, hs_ne, hs_eq, hs_false⟩
    · exact absurd (visible_ext_contradiction p q s hs_ne hs_eq hs_false hmem) False.elim
    · exact absurd (visible_ext_contradiction q p s hs_ne hs_eq hs_false (fun x => (hmem x).symm)) False.elim

-- ────────────────────────────────────────────────────────────────
-- Inexhaustibility (= ZFC Infinity)
-- ────────────────────────────────────────────────────────────────

/-! ### Inexhaustibility (= ZFC Infinity)

  **On the observer's side**

  The locus [] contains .mark p for every path p, since
  Visible [] p always holds. The injection n ↦ .mark (replicate n true)
  witnesses infinitely many distinct members. The observer can always
  observe more; there is no final observation. -/

/-- The injection witnessing infinitely many members of locus []. -/
def infinityWitness (n : ℕ) : InfObj := .mark (List.replicate n true)

/-- The infinity witness is injective. -/
theorem infinityWitness_injective : Function.Injective infinityWitness := by
  intro m n hmn
  simp [infinityWitness] at hmn
  exact hmn

/-- Every infinity witness is a member of locus []. -/
theorem infinityWitness_mem (n : ℕ) : infMem (infinityWitness n) (.locus []) := by
  apply Or.inl; exact ⟨List.replicate n true, rfl⟩

/-- Constructive pigeonhole: there is no injection from Fin (n+1) into Fin n. -/
theorem fin_pigeonhole (n : ℕ) : ∀ (f : Fin (n + 1) → Fin n), ¬Function.Injective f := by
  induction n with
  | zero => intro f _ ; exact Fin.elim0 (f ⟨0, Nat.zero_lt_one⟩)
  | succ n ih =>
    intro f hf
    set k := f (Fin.last (n + 1))
    have hne : ∀ i : Fin (n + 1), f (i.castSucc) ≠ k := by
      intro i heq; exact absurd (hf heq) (Fin.castSucc_ne_last i)
    let g : Fin (n + 1) → Fin n := fun i =>
      let v := f (Fin.castSucc i)
      if h : v.val < k.val then
        ⟨v.val, by omega⟩
      else
        ⟨v.val - 1, by
          have : v.val ≠ k.val := Fin.val_ne_of_ne (hne i)
          have := v.isLt; omega⟩
    have hg : Function.Injective g := by
      intro a b hab
      have hva_ne : (f a.castSucc).val ≠ k.val := Fin.val_ne_of_ne (hne a)
      have hvb_ne : (f b.castSucc).val ≠ k.val := Fin.val_ne_of_ne (hne b)
      have : f a.castSucc = f b.castSucc := by
        simp only [g] at hab
        set va := f a.castSucc
        set vb := f b.castSucc
        apply Fin.ext
        split at hab <;> split at hab <;> simp at hab <;> omega
      exact Fin.castSucc_injective _ (hf this)
    exact ih g hg

-- ZFC equivalent: Axiom of Infinity
/-- **Inexhaustibility** (= ZFC Infinity): There exists a locus with infinitely many members. -/
theorem observer_inexhaustibility :
    ∃ r : InfObj, infKind r = .locus ∧ Set.Infinite {x : InfObj | infMem x r} := by
  use .locus []
  refine ⟨rfl, ?_⟩
  intro hfin
  obtain @⟨n, e⟩ := hfin
  apply fin_pigeonhole n (fun i => e ⟨infinityWitness i, infinityWitness_mem i⟩)
  intro a b hab
  have h1 := e.injective hab
  simp [Subtype.mk.injEq, infinityWitness] at h1
  exact Fin.ext h1

-- ────────────────────────────────────────────────────────────────
-- Directionality (= ZFC Regularity)
-- ────────────────────────────────────────────────────────────────

/-! ### Directionality (= ZFC Regularity)

  **On the observer's side**

  Members of loci are always non-loci (ground, marks, or boundaries),
  and non-loci have no members at all. So every member of a locus is
  trivially disjoint from it. The observer does not unsee: membership is
  directed and has depth at most one. -/

-- ZFC equivalent: Axiom of Regularity (Foundation)
/-- **Directionality** (= ZFC Regularity): Every nonempty locus has a member
    disjoint from the locus. -/
theorem observer_directionality :
    ∀ (r : InfObj), infKind r = .locus →
    (∃ x, infMem x r) →
    ∃ x, infMem x r ∧ ∀ y, infMem y x → ¬infMem y r := by
  intro r hr ⟨x, hx⟩
  exact ⟨x, hx, fun y hy _ => by
    cases r with
    | ground | mark _ | boundary _ => nomatch hr
    | locus p =>
      cases x with
      | locus _ => nomatch hx
      | ground => nomatch hy
      | mark _ => nomatch hy
      | boundary _ => nomatch hy⟩

-- ZFC equivalent: Strong form of Regularity
/-- **Directionality (strong form)**: membership has depth exactly 1. No member of any locus
    is itself a container. -/
theorem observer_directionality_strong :
    ∀ (r : InfObj), infKind r = .locus →
    ∀ x, infMem x r → ∀ y, ¬infMem y x := by
  intro r hr x hx y
  cases r with
  | ground => nomatch hr
  | mark _ => nomatch hr
  | boundary _ => nomatch hr
  | locus _ =>
    cases x with
    | locus _ => nomatch hx
    | ground => intro hy; nomatch hy
    | mark _ => intro hy; nomatch hy
    | boundary _ => intro hy; nomatch hy

-- ════════════════════════════════════════════════════════════════
-- Part 1b: Across the Membrane
-- ════════════════════════════════════════════════════════════════

/-! ## Across the Membrane

  Six ZFC axioms are across the membrane. These are not failures
  but structural boundaries of observation. Each is a capacity the observer
  does not have because it requires the completed whole, and the observer is
  inside, building, never finished. They are across the membrane; the
  continuum has them.

  The six that are across the membrane are recovered across the membrane by the
  ContinuumAcross structure. -/

-- ────────────────────────────────────────────────────────────────
-- Null (= ZFC Empty Set) — across the membrane
-- ────────────────────────────────────────────────────────────────

/-! ### Null (= ZFC Empty Set)

  **Across the observer's boundary**

  The observer cannot produce an empty locus; every locus carries the
  trace of its own creation. Every locus contains its own mark and
  boundary, so no locus is empty. -/

-- ZFC equivalent: Axiom of Empty Set
/-- **Null — membrane proof** (= ZFC Empty Set): The observer cannot
    produce an empty locus; every locus carries the trace of its own creation. -/
theorem empty_set_across :
    ¬∃ r : InfObj, infKind r = .locus ∧ ∀ x, ¬infMem x r := by
  rintro ⟨r, hr, hempty⟩
  obtain ⟨p, rfl⟩ : ∃ p, r = InfObj.locus p := by cases r <;> simp_all
  exact hempty (.boundary p) (visible_refl p)

-- ────────────────────────────────────────────────────────────────
-- Pairing (= ZFC Pairing) — across the membrane
-- ────────────────────────────────────────────────────────────────

/-! ### Pairing (= ZFC Pairing)

  **Across the observer's boundary**

  Observations cannot be collected into observations; loci are containers
  but never elements. Regions cannot be members of any object, so pairing
  is across the membrane whenever one argument is a locus. -/

-- ZFC equivalent: Axiom of Pairing
/-- **Pairing — membrane proof** (= ZFC Pairing): Observations cannot be collected
    into observations; loci are containers but never elements. -/
theorem pairing_across :
    ¬∀ (a b : InfObj), ∃ r : InfObj, infKind r = .locus ∧
      infMem a r ∧ infMem b r := by
  intro h
  have := h (.locus []) (.locus [])
  obtain ⟨r, _, hm1, _⟩ := this
  cases r <;> simp [infMem] at hm1

-- ────────────────────────────────────────────────────────────────
-- Union (= ZFC Union) — across the membrane
-- ────────────────────────────────────────────────────────────────

/-! ### Union (= ZFC Union)

  **Across the observer's boundary**

  The observer cannot flatten nested observations; the kind system preserves
  depth. The union axiom requires loci to be members of loci. Since
  non-locus members have kind ≠ .locus, the inner existential
  is always vacuously false, forcing U to be empty — but no locus
  is empty. -/

-- ZFC equivalent: Axiom of Union
/-- **Union — membrane proof** (= ZFC Union): The observer cannot flatten
    nested observations; the kind system preserves depth. -/
theorem union_across :
    ¬∀ (F : InfObj), infKind F = .locus →
      ∃ U : InfObj, infKind U = .locus ∧
        ∀ x, infMem x U ↔ ∃ A, infMem A F ∧ infKind A = .locus ∧ infMem x A := by
  by_contra! h_contra
  obtain ⟨U, hU⟩ : ∃ U : InfObj, infKind U = .locus ∧ ∀ x, infMem x U ↔ ∃ A, infMem A (.locus []) ∧ infKind A = .locus ∧ infMem x A := h_contra (.locus []) rfl
  obtain ⟨hU_locus, hU_mem⟩ := hU
  obtain ⟨p, hp⟩ : ∃ p : List Bool, U = InfObj.locus p := by
    cases U <;> tauto
  specialize hU_mem ( InfObj.boundary p ) ; simp_all +decide [ Visible ]
  rcases hU_mem with ⟨ A, hA₁, hA₂, hA₃ ⟩ ; rcases A with ( _ | _ | _ | A ) <;> simp +decide at hA₁ hA₂ hA₃ ⊢

-- ────────────────────────────────────────────────────────────────
-- Power Set (= ZFC Power Set) — across the membrane
-- ────────────────────────────────────────────────────────────────

/-! ### Power Set (= ZFC Power Set)

  **Across the observer's boundary**

  The observer cannot form all sub-observations at once. The power set
  axiom requires loci to be members of loci, which the kind system
  prohibits. -/

-- ZFC equivalent: Axiom of Power Set (= Totality across the membrane)
/-- **Power Set — membrane proof** (= ZFC Power Set): The observer cannot form
    all sub-observations at once. -/
theorem power_set_across :
    ¬∀ (A : InfObj), infKind A = .locus →
      ∃ P : InfObj, infKind P = .locus ∧
        ∀ B, infMem B P ↔ (infKind B = .locus ∧ ∀ x, infMem x B → infMem x A) := by
  intro h
  have := h (.locus []) rfl
  obtain ⟨P, hP, hB⟩ := this
  have hm := (hB (.locus [])).mpr ⟨rfl, fun x hx => hx⟩
  obtain ⟨p, rfl⟩ : ∃ p, P = InfObj.locus p := by cases P <;> simp_all [infKind]
  cases InfObj.locus p <;> simp [infMem] at hm

-- ────────────────────────────────────────────────────────────────
-- Separation (= ZFC Separation) — across the membrane
-- ────────────────────────────────────────────────────────────────

/-! ### Separation (= ZFC Separation)

  **Across the observer's boundary**

  Membership is determined by path structure, not by arbitrary predicates
  the observer cannot select by property. Membership is rigidly determined
  by the Visible relation, so arbitrary predicate-based sub-loci cannot
  be constructed. -/

-- ZFC equivalent: Axiom Schema of Separation (Specification)
/-- **Separation — membrane proof** (= ZFC Separation): Membership is determined
    by path structure, not by arbitrary predicates; the observer cannot select
    by property. -/
theorem separation_across :
    ¬∀ (A : InfObj) (P : InfObj → Prop), infKind A = .locus →
      ∃ B : InfObj, infKind B = .locus ∧
        ∀ x, infMem x B ↔ infMem x A ∧ P x := by
  by_contra! h_contra
  obtain ⟨ B, hB₁, hB₂ ⟩ := h_contra ( .locus [ ] ) ( fun x => x = .ground ) ( by rfl ) ; rcases B with ( _ | _ | _ | _ | p ) <;> simp_all +decide
  specialize hB₂ ( InfObj.boundary ‹_› ) ; simp +decide at hB₂; ( ( have := hB₂; simp +decide [ Visible ] at this; ) )

-- ────────────────────────────────────────────────────────────────
-- Replacement (= ZFC Replacement) — across the membrane
-- ────────────────────────────────────────────────────────────────

/-! ### Replacement (= ZFC Replacement)

  **Across the observer's boundary**

  Arbitrary images of membership cannot be realized as loci; the observer
  cannot map observations to new observations. Every locus must contain its
  own mark and boundary, so arbitrary images of locus membership cannot
  be realized as loci. -/

-- ZFC equivalent: Axiom Schema of Replacement
/-- **Replacement — membrane proof** (= ZFC Replacement): Arbitrary images of
    membership cannot be realized as loci; the observer cannot map observations
    to new observations. -/
theorem replacement_across :
    ¬∀ (A : InfObj) (f : InfObj → InfObj), infKind A = .locus →
      ∃ B : InfObj, infKind B = .locus ∧
        ∀ y, infMem y B ↔ ∃ x, infMem x A ∧ f x = y := by
  set A : InfObj := .locus []
  set f : InfObj → InfObj := fun _ => .ground
  by_contra! h_contra
  obtain ⟨ B, hB₁, hB₂ ⟩ := h_contra A f rfl
  obtain ⟨ p, hp ⟩ : ∃ p : List Bool, B = .locus p := by
    cases B <;> tauto
  specialize hB₂ ( InfObj.boundary p ) ; simp_all +decide [ visible_refl ]

-- ════════════════════════════════════════════════════════════════
-- Part 2: The ContinuumAcross Structure
-- ════════════════════════════════════════════════════════════════

/-- **ContinuumAcross**: The structure across the membrane.

  Fields encode the irreducible axioms of the continuum:
  - `identity`: The observer's Identity, specifying an identity across the membrane
  - `totality`:       ZFC Power Set
  - `closure`:        ZFC Replacement
  - `flattening`:     ZFC Union

  The embedding from the observer carries void across the membrane:
  - `ObserverLocus`:    The type of loci in the observer's world
  - `embed`:          Lifts observer loci into the continuum
  - `void_locus`:    The observer's void locus
  - `void_empty`:     The embedded void has no members

  Void is not an axiom of the continuum. It is a property of the
  crossing — the observer provides it, the embedding carries it. -/
structure ContinuumAcross where
  /-- The carrier type of collections across the membrane. -/
  Collection : Type*
  /-- Membership relation between collections. -/
  Mem : Collection → Collection → Prop
  /-- The type of loci from the observer's side of the membrane. -/
  ObserverLocus : Type*
  /-- Embedding from the observer: lifts observer loci into the continuum. -/
  embed : ObserverLocus → Collection
  /-- The observer's void locus. -/
  void_locus : ObserverLocus
  /-- The embedded void has no members. Emptiness crosses the membrane. -/
  void_empty : ∀ x, ¬Mem x (embed void_locus)
  /-- **Identity** (= ZFC Extensionality): Two collections with identical
      membership are equal. Identity is the observer's axiom. The observer identifies.
      The act persists across the membrane. -/
  identity : ∀ A B, (∀ x, Mem x A ↔ Mem x B) → A = B
  /-- **Totality** (= ZFC Power Set): For any collection A, there exists the
      collection of all sub-collections of A. -/
  totality : ∀ A, ∃ P, ∀ B, Mem B P ↔ (∀ x, Mem x B → Mem x A)
  /-- **Closure** (= ZFC Replacement): For any collection A and function f,
      the image {f(x) | x ∈ A} is a collection. -/
  closure : ∀ (A : Collection) (f : Collection → Collection),
    ∃ B, ∀ y, Mem y B ↔ ∃ x, Mem x A ∧ f x = y
  /-- **Flattening** (= ZFC Union): For any collection F of collections,
      their union ⋃F exists. -/
  flattening : ∀ F, ∃ U, ∀ x, Mem x U ↔ ∃ A, Mem A F ∧ Mem x A

-- ════════════════════════════════════════════════════════════════
-- Part 3: Derived Axioms (Theorems)
-- ════════════════════════════════════════════════════════════════

/-! ## Derived Axioms

These axioms are theorems about any ContinuumAcross instance, not fields. -/

/-- The null collection (constructed from the embedded void). -/
noncomputable def ContinuumAcross.nullCollection (C : ContinuumAcross) : C.Collection :=
  C.embed C.void_locus

/-- The null collection has no members: immediate from void_empty. -/
theorem ContinuumAcross.nullCollection_spec (C : ContinuumAcross) :
    ∀ x, ¬C.Mem x C.nullCollection :=
  C.void_empty

/-- **Null** (= ZFC Empty Set): A collection with no members exists.
    Immediate from void_empty: the observer's void, carried across the
    membrane by the embedding, arrives as a collection that contains nothing. -/
theorem null (C : ContinuumAcross) :
    ∃ E, ∀ x, ¬C.Mem x E :=
  ⟨C.embed C.void_locus, C.void_empty⟩

/-- Uniqueness of the null collection. -/
theorem empty_unique (C : ContinuumAcross) (E₁ E₂ : C.Collection)
    (h₁ : ∀ x, ¬C.Mem x E₁) (h₂ : ∀ x, ¬C.Mem x E₂) :
    E₁ = E₂ :=
  C.identity E₁ E₂ (fun x =>
    ⟨fun h => absurd h (h₁ x), fun h => absurd h (h₂ x)⟩)

/-- 𝒫(∅) contains exactly the collections with no members. -/
theorem powerset_empty_spec (C : ContinuumAcross) :
    ∃ S, ∀ B, C.Mem B S ↔ (∀ x, ¬C.Mem x B) := by
  obtain ⟨P, hP⟩ := C.totality C.nullCollection
  exact ⟨P, fun B => (hP B).trans
    ⟨fun h x hx => absurd (h x hx) (C.nullCollection_spec x),
     fun h x hx => absurd hx (h x)⟩⟩

/-- Singletons exist: for any a, {a} exists. -/
theorem singleton_exists (C : ContinuumAcross) (a : C.Collection) :
    ∃ S, ∀ x, C.Mem x S ↔ x = a := by
  obtain ⟨PE, hPE⟩ := powerset_empty_spec C
  obtain ⟨B, hB⟩ := C.closure PE (fun _ => a)
  exact ⟨B, fun x => (hB x).trans
    ⟨fun ⟨_, _, h⟩ => h.symm,
     fun h => ⟨C.nullCollection, (hPE _).mpr C.nullCollection_spec, h.symm⟩⟩⟩

/-- Two-element set {∅, {∅}} exists. -/
theorem two_element_set_exists (C : ContinuumAcross) :
    ∃ T e₁ e₂, e₁ ≠ e₂ ∧ (∀ x, C.Mem x T ↔ (x = e₁ ∨ x = e₂)) := by
  obtain ⟨S, hS⟩ := singleton_exists C C.nullCollection
  obtain ⟨P, hP⟩ := C.totality S
  have empty_in_S : C.Mem C.nullCollection S := (hS _).mpr rfl
  have hne : C.nullCollection ≠ S := by
    intro h; rw [← h] at empty_in_S; exact C.nullCollection_spec _ empty_in_S
  refine ⟨P, C.nullCollection, S, hne, fun x => ?_⟩
  rw [hP x]
  constructor
  · intro hx
    by_cases h : ∃ y, C.Mem y x
    · right; apply C.identity; intro z; constructor
      · intro hz; exact (hS z).mpr ((hS z).mp (hx z hz))
      · intro hz
        obtain ⟨y, hy⟩ := h
        have : y = C.nullCollection := (hS y).mp (hx y hy)
        rw [hS z] at hz; subst hz; rw [this] at hy; exact hy
    · left; push_neg at h; apply C.identity; intro z
      exact ⟨fun hz => absurd hz (h z), fun hz => absurd hz (C.nullCollection_spec z)⟩
  · intro hx; rcases hx with rfl | rfl
    · intro _ hx; exact absurd hx (C.nullCollection_spec _)
    · intro y hy; exact hy

/-- **ZFC Separation** — derived from Closure + Flattening + the embedded void. -/
theorem separation (C : ContinuumAcross) (A : C.Collection) (P : C.Collection → Prop) :
    ∃ B, ∀ y, C.Mem y B ↔ C.Mem y A ∧ P y := by
  have sing : ∀ a : C.Collection, ∃ S, ∀ x, C.Mem x S ↔ x = a := singleton_exists C
  let singleton : C.Collection → C.Collection := fun a => (sing a).choose
  have h_sing : ∀ a x, C.Mem x (singleton a) ↔ x = a := fun a => (sing a).choose_spec
  let f : C.Collection → C.Collection := fun x =>
    if P x then singleton x else C.nullCollection
  obtain ⟨imgB, himgB⟩ := C.closure A f
  obtain ⟨U, hU⟩ := C.flattening imgB
  refine ⟨U, fun y => ?_⟩
  rw [hU y]
  constructor
  · rintro ⟨S, hS_in_B, hy_in_S⟩
    rw [himgB S] at hS_in_B
    obtain ⟨x, hx_in_A, rfl⟩ := hS_in_B
    show C.Mem y A ∧ P y
    by_cases hPx : P x
    · have : f x = singleton x := if_pos hPx
      rw [this] at hy_in_S; rw [h_sing x y] at hy_in_S; subst hy_in_S
      exact ⟨hx_in_A, hPx⟩
    · have : f x = C.nullCollection := if_neg hPx
      rw [this] at hy_in_S; exact absurd hy_in_S (C.nullCollection_spec y)
  · rintro ⟨hy_in_A, hPy⟩
    exact ⟨f y, (himgB _).mpr ⟨y, hy_in_A, rfl⟩,
      by show C.Mem y (if P y then singleton y else C.nullCollection)
         rw [if_pos hPy]; exact (h_sing y y).mpr rfl⟩

/-- **ZFC Pairing** — derived from Closure + two-element set. -/
theorem pairing (C : ContinuumAcross) (a b : C.Collection) :
    ∃ T, ∀ x, C.Mem x T ↔ (x = a ∨ x = b) := by
  obtain ⟨T, e₁, e₂, hne, hT⟩ := two_element_set_exists C
  let f : C.Collection → C.Collection := fun x =>
    if x = e₁ then a else if x = e₂ then b else a
  have hf₁ : f e₁ = a := if_pos rfl
  have hf₂ : f e₂ = b := by
    show (if e₂ = e₁ then a else if e₂ = e₂ then b else a) = b
    rw [if_neg hne.symm, if_pos rfl]
  obtain ⟨B, hB⟩ := C.closure T f
  refine ⟨B, fun x => ?_⟩
  rw [hB x]
  constructor
  · rintro ⟨z, hz_in_T, rfl⟩
    rcases (hT z).mp hz_in_T with rfl | rfl
    · exact Or.inl hf₁
    · exact Or.inr hf₂
  · intro hx; rcases hx with rfl | rfl
    · exact ⟨e₁, (hT e₁).mpr (Or.inl rfl), hf₁⟩
    · exact ⟨e₂, (hT e₂).mpr (Or.inr rfl), hf₂⟩

-- ════════════════════════════════════════════════════════════════
-- Part 4: ZFSet Model (Consistency)
-- ════════════════════════════════════════════════════════════════

/-! ## Consistency

We construct a concrete model of ContinuumAcross using Mathlib's `ZFSet`.

The Closure (Replacement) axiom requires constructing the image set
directly at the `PSet` level, bypassing the `Definable₁` constraint
of `ZFSet.image`. -/

/-- Construct the image of a ZFSet under an arbitrary function, at the PSet level. -/
noncomputable def zfImage (f : ZFSet → ZFSet) (A : ZFSet) : ZFSet :=
  ⟦PSet.mk A.out.Type (fun i => (f ⟦A.out.Func i⟧).out)⟧

/--
Membership in `zfImage f A` characterizes the image exactly.
-/
theorem mem_zfImage (f : ZFSet → ZFSet) (A y : ZFSet) :
    y ∈ zfImage f A ↔ ∃ x ∈ A, f x = y := by
  refine ⟨ fun hy => ?_, ?_ ⟩
  · obtain ⟨ i, hi ⟩ := Quotient.exists_rep y
    rw [ ← hi ] at hy ⊢
    obtain ⟨ j, hj ⟩ := hy
    refine ⟨ ⟦ ( Quotient.out A ).Func j⟧, ?_, ?_ ⟩
    · convert ZFSet.mk_mem_iff.mpr ?_
      rotate_left
      exact Quotient.out A
      · exact PSet.func_mem (Quotient.out A) j
      · exact Eq.symm ( Quotient.out_eq' _ )
    · rw [ eq_comm, ← Quotient.out_eq ( f ⟦ ( Quotient.out A ).Func j⟧ ) ]
      exact Quotient.sound hj
  · intro h
    obtain ⟨x, hx_A, hx_eq⟩ := h
    have hx_image : x ∈ A := hx_A
    have hy_image : y ∈ zfImage f A := by
      obtain ⟨i, hi⟩ : ∃ i : A.out.Type, PSet.Equiv x.out (A.out.Func i) := by
        have := hx_image
        convert this using 1
        convert ZFSet.mk_mem_iff.symm
        · exact Eq.symm ( Quotient.out_eq' _ )
        · exact Eq.symm ( Quotient.out_eq' x )
      rw [ ← hx_eq ]
      convert ZFSet.mk_mem_iff.mpr ?_
      rotate_left
      exact ( Quotient.out ( f ⟦ ( Quotient.out A ).Func i⟧ ) )
      · exact ⟨ i, by aesop ⟩
      · convert congr_arg f ( Quotient.sound hi ) using 1
        · exact congr_arg f ( Eq.symm <| Quotient.out_eq' x )
        · exact ZFSet.mk_out (f ⟦(Quotient.out A).Func i⟧)
    exact hy_image

/-- **Consistency**: `ContinuumAcross` is satisfiable (ZFSet is a model). -/
noncomputable def zfsetModel : ContinuumAcross where
  Collection := ZFSet
  Mem := (· ∈ ·)
  ObserverLocus := Unit
  embed := fun _ => ∅
  void_locus := ()
  void_empty := fun x => ZFSet.notMem_empty x
  identity := fun _ _ h => ZFSet.ext (fun z => h z)
  totality := fun A => ⟨A.powerset, fun _ => ZFSet.mem_powerset⟩
  closure := fun A f => ⟨zfImage f A, fun _ => mem_zfImage f A _⟩
  flattening := fun F => ⟨F.sUnion, fun _ => ZFSet.mem_sUnion⟩

-- ════════════════════════════════════════════════════════════════
-- Part 5: Crossing Structure
-- ════════════════════════════════════════════════════════════════

/-! ## Crossing

Connects the structure across the membrane to the observer, through
the lossy binary projection ℝ → List Bool. -/

/-- **Crossing**: A connection from a ContinuumAcross to the observer's
    binary tree, mediated by the membrane. -/
structure Crossing where
  /-- The structure across the membrane. -/
  through : ContinuumAcross
  /-- Interpretation: each collection has a real-valued representative in [0,1). -/
  toReal : through.Collection → ℝ
  /-- The real values lie in [0,1). -/
  toReal_range : ∀ c, 0 ≤ toReal c ∧ toReal c < 1

/-- The combined projection: Collection → List Bool at depth n. -/
noncomputable def Crossing.cross (D : Crossing) (n : ℕ) (c : D.through.Collection) :
    List Bool :=
  OUMembrane.project n (D.toReal c)

/-- Paths produced by crossing have the correct length. -/
theorem Crossing.cross_length (D : Crossing) (n : ℕ) (c : D.through.Collection) :
    (D.cross n c).length = n :=
  OUMembrane.project_length n (D.toReal c)

/-- Crossing is compatible: truncating depth n+1 recovers depth n. -/
theorem Crossing.cross_compatible (D : Crossing) (n : ℕ) (c : D.through.Collection) :
    (D.cross (n + 1) c).take n = D.cross n c :=
  OUMembrane.project_compatible n (D.toReal c) (D.toReal_range c)

/-- The ZFSet model admits a crossing via the constant-zero interpretation. -/
noncomputable def zfsetCrossing : Crossing where
  through := zfsetModel
  toReal := fun _ => 0
  toReal_range := fun _ => ⟨le_refl 0, by norm_num⟩

-- ════════════════════════════════════════════════════════════════
-- Part 6: Re-exported Membrane Theorems
-- ════════════════════════════════════════════════════════════════

/-! ## Membrane Properties (re-exported)

The membrane is the Axiom of Choice instantiated as lossy binary projection. -/

/-- The membrane projection is not injective at any positive depth. -/
theorem membrane_not_injective (n : ℕ) (hn : 0 < n) :
    ∃ r₁ r₂ : ℝ, 0 ≤ r₁ ∧ r₁ < 1 ∧ 0 ≤ r₂ ∧ r₂ < 1 ∧
    r₁ ≠ r₂ ∧ OUMembrane.project n r₁ = OUMembrane.project n r₂ :=
  OUMembrane.project_not_injective n hn

/-- No finite inverse exists for the membrane projection. -/
theorem membrane_no_inverse (n : ℕ) (hn : 0 < n) :
    ¬∃ (f : List Bool → ℝ), ∀ r, 0 ≤ r → r < 1 → f (OUMembrane.project n r) = r :=
  OUMembrane.no_finite_inverse n hn

/-- Resolution converges: the membrane becomes exact in the infinite limit. -/
theorem membrane_resolution_converges :
    Filter.Tendsto (fun n => (1 : ℝ) / 2 ^ n) Filter.atTop (nhds 0) :=
  OUMembrane.resolution_converges

/-- Agreement at all depths implies equality: the asymptotic return. -/
theorem membrane_asymptotic_return (r₁ r₂ : ℝ)
    (hr₁ : 0 ≤ r₁ ∧ r₁ < 1) (hr₂ : 0 ≤ r₂ ∧ r₂ < 1)
    (h : ∀ n, OUMembrane.project n r₁ = OUMembrane.project n r₂) :
    r₁ = r₂ :=
  OUMembrane.asymptotic_return r₁ r₂ hr₁ hr₂ h

-- ════════════════════════════════════════════════════════════════
-- Part 7: Distribution Verification
-- ════════════════════════════════════════════════════════════════

/-! ## Distribution Verification -/

/-- The six ZFC axioms that are across the membrane. -/
theorem six_across :
    (¬∃ r : InfObj, infKind r = .locus ∧ ∀ x, ¬infMem x r) ∧
    (¬∀ (a b : InfObj), ∃ r, infKind r = .locus ∧ infMem a r ∧ infMem b r) ∧
    (¬∀ (F : InfObj), infKind F = .locus →
      ∃ U, infKind U = .locus ∧
        ∀ x, infMem x U ↔ ∃ A, infMem A F ∧ infKind A = .locus ∧ infMem x A) ∧
    (¬∀ (A : InfObj), infKind A = .locus →
      ∃ P, infKind P = .locus ∧
        ∀ B, infMem B P ↔ (infKind B = .locus ∧ ∀ x, infMem x B → infMem x A)) ∧
    (¬∀ (A : InfObj) (P : InfObj → Prop), infKind A = .locus →
      ∃ B, infKind B = .locus ∧ ∀ x, infMem x B ↔ infMem x A ∧ P x) ∧
    (¬∀ (A : InfObj) (f : InfObj → InfObj), infKind A = .locus →
      ∃ B, infKind B = .locus ∧ ∀ y, infMem y B ↔ ∃ x, infMem x A ∧ f x = y) :=
  ⟨empty_set_across,
   pairing_across,
   union_across,
   power_set_across,
   separation_across,
   replacement_across⟩

/-- The three ZFC axioms within the observer's boundary. -/
theorem three_within :
    (∀ (A B : InfObj), infKind A = .locus → infKind B = .locus →
      (∀ x, infMem x A ↔ infMem x B) → A = B) ∧
    (∃ r : InfObj, infKind r = .locus ∧ Set.Infinite {x | infMem x r}) ∧
    (∀ (r : InfObj), infKind r = .locus →
      (∃ x, infMem x r) →
      ∃ x, infMem x r ∧ ∀ y, infMem y x → ¬infMem y r) :=
  ⟨observer_identity, observer_inexhaustibility, observer_directionality⟩

end Continuum

-- ════════════════════════════════════════════════════════════════
-- Part 8: Observer Categoricity
--
-- The locusAt/obsMap infrastructure for mapping InfObj into any
-- Observer, culminating in the categoricity theorem: every Observer
-- is isomorphic to infModel. Axiom-free throughout.
-- ════════════════════════════════════════════════════════════════

namespace OU.Observer

open OUDiscrete OU Continuum

theorem locusAt_is_locus' (F : Observer) (cur : F.Obj) (p : List Bool)
    (hcur : F.toSystem.kind cur = .locus) :
    F.toSystem.kind (F.locusAt cur p) = .locus := by
  induction p generalizing cur with
  | nil => exact hcur
  | cons b _ ih =>
    cases b <;> simp only [Observer.locusAt]
    all_goals (simp only [dif_pos hcur]; apply ih; first | exact F.toSystem.complement_is_locus _ _ _ _ | exact F.toSystem.indication_is_locus _ _)

/-- The canonical map from InfObj into any Observer. -/
def obsMap (F : Observer) : InfObj → F.Obj
  | .ground => F.ground
  | .locus p => F.locusAt F.toSystem.origin p
  | .mark p => F.markOf (F.locusAt F.toSystem.origin p)
  | .boundary p => F.toSystem.bd (F.locusAt F.toSystem.origin p)
      (locusAt_is_locus' F F.toSystem.origin p F.toSystem.origin_is_locus)

/-- Helper: locusAt is identity when kind cur ≠ .locus -/
private theorem locusAt_of_not_locus (F : Observer) (cur : F.Obj) (p : List Bool)
    (h : ¬(F.kind cur = ObjKind.locus)) : F.locusAt cur p = cur := by
  induction p with
  | nil => rfl
  | cons b _ _ =>
    cases b
    · rw [Observer.locusAt.eq_3, dif_neg h]
    · rw [Observer.locusAt.eq_2, dif_neg h]

theorem locusAt_append (F : Observer) (cur : F.Obj) (p q : List Bool) :
    F.locusAt cur (p ++ q) = F.locusAt (F.locusAt cur p) q := by
  induction p generalizing cur with
  | nil => rfl
  | cons b p' ih =>
    cases b
    · rw [show (false :: p') ++ q = false :: (p' ++ q) from rfl,
          Observer.locusAt.eq_3, Observer.locusAt.eq_3]
      by_cases h : F.kind cur = ObjKind.locus
      · rw [dif_pos h, dif_pos h]; exact ih _
      · rw [dif_neg h, dif_neg h]; exact (locusAt_of_not_locus F cur q h).symm
    · rw [show (true :: p') ++ q = true :: (p' ++ q) from rfl,
          Observer.locusAt.eq_2, Observer.locusAt.eq_2]
      by_cases h : F.kind cur = ObjKind.locus
      · rw [dif_pos h, dif_pos h]; exact ih _
      · rw [dif_neg h, dif_neg h]; exact (locusAt_of_not_locus F cur q h).symm

theorem locusAt_is_locus (F : Observer) (cur : F.Obj) (p : List Bool)
    (hcur : F.toSystem.kind cur = .locus) :
    F.toSystem.kind (F.locusAt cur p) = .locus :=
  locusAt_is_locus' F cur p hcur

theorem locusAt_mem_subset (F : Observer) (cur : F.Obj) (p : List Bool)
    (hcur : F.toSystem.kind cur = .locus) (x : F.Obj) :
    F.toSystem.mem x (F.locusAt cur p) → F.toSystem.mem x cur := by
  induction p generalizing cur with
  | nil => exact id
  | cons b rest ih =>
    intro hx
    have hru := F.toSystem.host_unique (F.markOf cur) (F.markOf_kind cur hcur) cur (F.markOf_drawn cur hcur) cur (F.markOf_drawn cur hcur)
    cases b <;> simp only [Observer.locusAt, dif_pos hcur] at hx
    · -- false case: child = Complement
      have hmem_child := ih _ (F.toSystem.complement_is_locus _ _ _ _) hx
      have hcons := (F.toSystem.ax3_conservation (F.markOf cur) (F.markOf_kind cur hcur) cur (F.markOf_drawn cur hcur) x).mpr
      rw [← hru] at hcons
      exact hcons (Or.inr (Or.inl hmem_child))
    · -- true case: child = Indication
      have hmem_child := ih _ (F.toSystem.indication_is_locus _ _) hx
      have hcons := (F.toSystem.ax3_conservation (F.markOf cur) (F.markOf_kind cur hcur) cur (F.markOf_drawn cur hcur) x).mpr
      rw [← hru] at hcons
      exact hcons (Or.inl hmem_child)

theorem locusAt_disjoint (F : Observer) (cur : F.Obj)
    (hcur : F.toSystem.kind cur = .locus)
    (p q : List Bool) (x : F.Obj) :
    F.toSystem.mem x (F.locusAt (F.indOf cur hcur) p) →
    ¬F.toSystem.mem x (F.locusAt (F.cmpOf cur hcur) q) := by
    intro hx_mem hx_mem'
    apply F.ax3_separation (F.markOf cur) (F.markOf_kind cur hcur) cur (F.markOf_drawn cur hcur)
    exact ⟨ locusAt_mem_subset F _ _ ( F.toSystem.indication_is_locus _ _) _ hx_mem, locusAt_mem_subset F _ _ ( F.toSystem.complement_is_locus _ _ _ _) _ hx_mem' ⟩

theorem locusAt_has_member (F : Observer) (cur : F.Obj) (p : List Bool)
    (hcur : F.toSystem.kind cur = .locus) :
    ∃ x, F.toSystem.mem x (F.locusAt cur p) := by
      induction p generalizing cur with
      | nil => exact ⟨_, F.mark_persists cur hcur [] (fun _ hb => nomatch hb)⟩
      | cons b rest ih =>
        cases b
        · -- false: child = Complement
          rw [Observer.locusAt, dif_pos hcur]
          exact ih _ (F.toSystem.complement_is_locus _ _ _ _)
        · -- true: child = Indication
          rw [Observer.locusAt, dif_pos hcur]
          exact ih _ (F.toSystem.indication_is_locus _ _)

/--
locusAt cur (b :: p) is a strict sublocus of cur: there exists a member of cur not in locusAt cur (b::p).
-/
theorem locusAt_strict (F : Observer) (cur : F.Obj) (b : Bool) (p : List Bool)
    (hcur : F.toSystem.kind cur = .locus) :
    ∃ x, F.toSystem.mem x cur ∧ ¬F.toSystem.mem x (F.locusAt cur (b :: p)) := by
      cases b
      · -- b = false: child = Complement. Find a member of Indication that's not in Complement.
        obtain ⟨x, hx⟩ := locusAt_has_member F (F.indOf cur hcur) [] (F.toSystem.indication_is_locus _ _)
        refine ⟨x, ?_, ?_⟩
        · exact locusAt_mem_subset F cur [true] hcur x (by rw [Observer.locusAt, dif_pos hcur]; exact hx)
        · intro hmem
          have hmem' : F.toSystem.mem x (F.cmpOf cur hcur) :=
            locusAt_mem_subset F _ p (F.toSystem.complement_is_locus _ _ _ _) x
              (by rw [Observer.locusAt, dif_pos hcur] at hmem; exact hmem)
          exact F.toSystem.ax3_separation (F.markOf cur) (F.markOf_kind cur hcur) cur (F.markOf_drawn cur hcur) x ⟨hx, hmem'⟩
      · -- b = true: child = Indication. Find x in host not in Indication (nontriviality).
        obtain ⟨x, hx_host, hx_not_ind, _⟩ := F.toSystem.ax4_nontriviality
          (F.markOf cur) (F.markOf_kind cur hcur) cur (F.markOf_drawn cur hcur)
        have hx_cur : F.toSystem.mem x cur := by
          have heq := F.toSystem.host_unique (F.markOf cur) (F.markOf_kind cur hcur) cur (F.markOf_drawn cur hcur) cur (F.markOf_drawn cur hcur)
          rw [heq]; exact hx_host
        refine ⟨x, hx_cur, ?_⟩
        intro hmem
        have : F.toSystem.mem x (F.indOf cur hcur) :=
          locusAt_mem_subset F _ p (F.toSystem.indication_is_locus _ _) x
            (by rw [Observer.locusAt, dif_pos hcur] at hmem; exact hmem)
        exact hx_not_ind this

private theorem locusAt_ne_of_ne (F : Observer) (cur : F.Obj)
    (hcur : F.toSystem.kind cur = .locus) (p q : List Bool) (hne : p ≠ q) :
    F.locusAt cur p ≠ F.locusAt cur q := by
      intro heq
      induction p generalizing q cur with
      | nil =>
        match q, hne with
        | b :: q', _ =>
          obtain ⟨x, hx_in, hx_not⟩ := locusAt_strict F cur b q' hcur
          exact hx_not (heq ▸ hx_in)
      | cons b₁ p' ih =>
        match q, hne with
        | [], hne =>
          obtain ⟨x, hx_in, hx_not⟩ := locusAt_strict F cur b₁ p' hcur
          exact hx_not (heq.symm ▸ hx_in)
        | b₂ :: q', hne =>
          cases b₁ <;> cases b₂
          · -- false, false: both go to Complement, use IH
            have hne' : p' ≠ q' := fun h => hne (congrArg (false :: ·) h)
            have hcur' := F.toSystem.complement_is_locus (F.markOf cur) (F.markOf_kind cur hcur) cur (F.markOf_drawn cur hcur)
            have hp : F.locusAt cur (false :: p') = F.locusAt (F.cmpOf cur hcur) p' := by
              rw [Observer.locusAt, dif_pos hcur]
            have hq : F.locusAt cur (false :: q') = F.locusAt (F.cmpOf cur hcur) q' := by
              rw [Observer.locusAt, dif_pos hcur]
            exact ih (F.cmpOf cur hcur) hcur' q' hne' (by rw [← hp, ← hq]; exact heq)
          · -- false, true: paths diverge, use locusAt_has_member + locusAt_disjoint
            obtain ⟨x, hx⟩ := locusAt_has_member F (F.cmpOf cur hcur) p' (F.toSystem.complement_is_locus _ _ _ _)
            have h1 : F.locusAt cur (false :: p') = F.locusAt (F.cmpOf cur hcur) p' := by
              rw [Observer.locusAt, dif_pos hcur]
            have h2 : F.locusAt cur (true :: q') = F.locusAt (F.indOf cur hcur) q' := by
              rw [Observer.locusAt, dif_pos hcur]
            have hx_ind : F.toSystem.mem x (F.locusAt (F.indOf cur hcur) q') := by
              rw [← h2, ← heq, h1]; exact hx
            exact locusAt_disjoint F cur hcur q' p' x hx_ind hx
          · -- true, false: symmetric
            obtain ⟨x, hx⟩ := locusAt_has_member F (F.indOf cur hcur) p' (F.toSystem.indication_is_locus _ _)
            have h1 : F.locusAt cur (true :: p') = F.locusAt (F.indOf cur hcur) p' := by
              rw [Observer.locusAt, dif_pos hcur]
            have h2 : F.locusAt cur (false :: q') = F.locusAt (F.cmpOf cur hcur) q' := by
              rw [Observer.locusAt, dif_pos hcur]
            have hx_compl : F.toSystem.mem x (F.locusAt (F.cmpOf cur hcur) q') := by
              rw [← h2, ← heq, h1]; exact hx
            exact locusAt_disjoint F cur hcur p' q' x hx hx_compl
          · -- true, true: both go to Indication, use IH
            have hne' : p' ≠ q' := fun h => hne (congrArg (true :: ·) h)
            have hcur' := F.toSystem.indication_is_locus (F.markOf cur) (F.markOf_kind cur hcur)
            have hp : F.locusAt cur (true :: p') = F.locusAt (F.indOf cur hcur) p' := by
              rw [Observer.locusAt, dif_pos hcur]
            have hq : F.locusAt cur (true :: q') = F.locusAt (F.indOf cur hcur) q' := by
              rw [Observer.locusAt, dif_pos hcur]
            exact ih (F.indOf cur hcur) hcur' q' hne' (by rw [← hp, ← hq]; exact heq)

theorem locusAt_injective (F : Observer) (cur : F.Obj)
    (hcur : F.toSystem.kind cur = .locus) :
    Function.Injective (F.locusAt cur) := by
      intro p q h
      exact if hpq : p = q then hpq
        else absurd h (locusAt_ne_of_ne F cur hcur p q hpq)

theorem obsMap_kind (F : Observer) (x : InfObj) :
    F.toSystem.kind (F.obsMap x) = infKind x := by
      cases x with
      | ground => exact F.ground_kind
      | locus p => exact locusAt_is_locus' F _ _ F.toSystem.origin_is_locus
      | mark p => exact F.markOf_kind _ (locusAt_is_locus' _ _ _ F.toSystem.origin_is_locus)
      | boundary p => exact F.toSystem.bd_is_boundary _ (locusAt_is_locus' F _ _ F.toSystem.origin_is_locus)

private theorem obsMap_injective_mark (F : Observer) (p q : List Bool)
    (hxy : F.markOf (F.locusAt F.origin p) = F.markOf (F.locusAt F.origin q)) :
    F.locusAt F.origin p = F.locusAt F.origin q := by
  have hd_p := F.markOf_drawn (F.locusAt F.origin p) (locusAt_is_locus' F _ p F.origin_is_locus)
  have hd_q : F.toSystem.DrawnIn (F.markOf (F.locusAt F.origin p)) (F.locusAt F.origin q) :=
    hxy ▸ F.markOf_drawn (F.locusAt F.origin q) (locusAt_is_locus' F _ q F.origin_is_locus)
  have h1 := F.toSystem.host_unique
    (F.markOf (F.locusAt F.origin p))
    (F.markOf_kind _ (locusAt_is_locus' F _ p F.origin_is_locus))
    (F.locusAt F.origin p) hd_p
    (F.locusAt F.origin p) hd_p
  have h2 := F.toSystem.host_unique
    (F.markOf (F.locusAt F.origin p))
    (F.markOf_kind _ (locusAt_is_locus' F _ p F.origin_is_locus))
    (F.locusAt F.origin p) hd_p
    (F.locusAt F.origin q) hd_q
  exact h1.trans h2.symm

theorem obsMap_injective (F : Observer) : Function.Injective F.obsMap := by
  intro x y hxy
  have hkind : infKind x = infKind y :=
    (F.obsMap_kind x).symm.trans (hxy ▸ F.obsMap_kind y)
  match x, y, hkind, hxy with
  | .ground, .ground, _, _ => rfl
  | .locus p, .locus q, _, hxy =>
    exact congrArg _ (F.locusAt_injective _ F.origin_is_locus hxy)
  | .mark p, .mark q, _, hxy =>
    exact congrArg _ (F.locusAt_injective _ F.origin_is_locus (obsMap_injective_mark F _ _ hxy))
  | .boundary p, .boundary q, _, hxy =>
    exact congrArg _ (F.locusAt_injective _ F.origin_is_locus
      (F.bd_injective _ _ (locusAt_is_locus' F _ _ F.origin_is_locus) (locusAt_is_locus' F _ _ F.origin_is_locus) hxy))

theorem obsMap_Indication (F : Observer) (p : List Bool) :
    F.obsMap (.locus (p ++ [true])) =
      F.toSystem.ind (F.obsMap (.mark p)) (by
        show F.toSystem.kind (F.obsMap (.mark p)) = .mark
        exact F.obsMap_kind (.mark p)) := by
          convert locusAt_append F F.toSystem.origin p [ true ] using 1;
          unfold Observer.locusAt;
          rw [ dif_pos ];
          convert rfl;
          exact locusAt_is_locus F F.toSystem.origin p F.toSystem.origin_is_locus

theorem obsMap_Complement (F : Observer) (p : List Bool) :
    F.obsMap (.locus (p ++ [false])) =
      F.toSystem.cmp (F.obsMap (.mark p)) (by
        show F.toSystem.kind (F.obsMap (.mark p)) = .mark
        exact F.obsMap_kind (.mark p)) (F.obsMap (.locus p)) (by
          convert F.markOf_drawn _ _;
          exact locusAt_is_locus' F F.origin p F.toSystem.origin_is_locus) := by
            have h_locusAt_append : F.locusAt F.toSystem.origin (p ++ [false]) = F.toSystem.Complement
              (F.markOf (F.locusAt F.toSystem.origin p))
              (F.markOf_kind _ (locusAt_is_locus' _ _ _ F.toSystem.origin_is_locus))
              (F.locusAt F.toSystem.origin p)
              (F.markOf_drawn _ (locusAt_is_locus' _ _ _ F.toSystem.origin_is_locus)) := by
              rw [ locusAt_append ];
              exact dif_pos ( locusAt_is_locus F F.origin p F.toSystem.origin_is_locus )
            generalize_proofs at *;
            convert h_locusAt_append using 1

theorem obsMap_Bd (F : Observer) (p : List Bool) :
    F.obsMap (.boundary p) = F.toSystem.bd (F.obsMap (.locus p)) (by
      exact locusAt_is_locus F F.toSystem.origin p F.toSystem.origin_is_locus) := by rfl

/-- Helper: any locus in F is obsMap of some .locus p -/
theorem obsMap_surj_locus (F : Observer) (r : F.Obj) (hr : F.toSystem.kind r = .locus)
    (a : InfObj) (ha : F.obsMap a = r) : ∃ p, a = .locus p := by
  have hk := F.obsMap_kind a
  rw [ha] at hk
  match a, hk with
  | .locus p, _ => exact ⟨p, rfl⟩
  | .ground, hk => cases hk.symm.trans hr
  | .mark _, hk => cases hk.symm.trans hr
  | .boundary _, hk => cases hk.symm.trans hr

theorem obsMap_surjective (F : Observer) : Function.Surjective F.obsMap := by
  intro x
  have hreach := F.generated x
  induction hreach with
  | ofOrigin => exact ⟨.locus [], rfl⟩
  | ground g hg => exact ⟨.ground, (F.groundUnique g hg).symm⟩
  | indication r _ hr hm ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨p, rfl⟩ := F.obsMap_surj_locus r hr a ha
    refine ⟨.locus (p ++ [true]), ?_⟩
    rw [obsMap_Indication]; congr 1; exact congr_arg F.markOf ha
  | complement r _ hr hm hd ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨p, rfl⟩ := F.obsMap_surj_locus r hr a ha
    refine ⟨.locus (p ++ [false]), ?_⟩
    rw [obsMap_Complement]; congr 1; exact congr_arg F.markOf ha
  | mark r _ hr ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨p, rfl⟩ := F.obsMap_surj_locus r hr a ha
    exact ⟨.mark p, congr_arg F.markOf ha⟩
  | boundary r _ hr ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨p, rfl⟩ := F.obsMap_surj_locus r hr a ha
    refine ⟨.boundary p, ?_⟩
    simp only [obsMap_Bd]; unfold System.bd; congr 1

/--
Forward: Visible q p → markOf(locusAt origin p) ∈ locusAt origin q
-/
theorem mark_mem_of_visible (F : Observer) (p q : List Bool) :
    Visible q p → F.toSystem.mem (F.markOf (F.locusAt F.origin p)) (F.locusAt F.origin q) := by
      rintro (⟨t, rfl⟩ | ⟨s, rfl, hs⟩)
      · -- p = q ++ t, so markOf(locusAt origin (q++t)) ∈ locusAt origin (q++t) and then lift to q
        rw [locusAt_append]
        apply locusAt_mem_subset F _ t (locusAt_is_locus' F _ q F.origin_is_locus)
        have h := F.mark_persists _ (locusAt_is_locus' F _ (q ++ t) F.origin_is_locus) [] (fun _ hb => nomatch hb)
        conv at h => rw [← F.locusAt_eq_system (locusAt_is_locus' F _ (q ++ t) F.origin_is_locus)]
        change F.mem (F.markOf (F.locusAt F.origin (q ++ t))) (F.locusAt F.origin (q ++ t)) at h
        simp only [locusAt_append] at h
        exact h
      · -- q = p ++ s with true ∉ s
        rw [locusAt_append]
        have hs' : ∀ b ∈ s, b = false := fun b hb => by
          have := hs b hb; cases b <;> (first | rfl | exact this)
        have h := F.mark_persists _ (locusAt_is_locus' F _ p F.origin_is_locus) s hs'
        conv at h => rw [← F.locusAt_eq_system (locusAt_is_locus' F _ p F.origin_is_locus)]
        exact h

/--
Forward: Visible q p → Bd(locusAt origin p) ∈ locusAt origin q
-/
theorem bd_mem_of_visible (F : Observer) (p q : List Bool) :
    Visible q p → F.toSystem.mem (F.toSystem.bd (F.locusAt F.origin p)
      (locusAt_is_locus' F F.origin p F.origin_is_locus)) (F.locusAt F.origin q) := by
        rintro (⟨t, rfl⟩ | ⟨s, rfl, hs⟩)
        · apply locusAt_mem_subset F _ t (locusAt_is_locus' F _ q F.origin_is_locus)
          have h := F.bd_persists _ (locusAt_is_locus' F _ (q ++ t) F.origin_is_locus) [] (fun _ hb => nomatch hb)
          conv at h => rw [← F.locusAt_eq_system (locusAt_is_locus' F _ (q ++ t) F.origin_is_locus)]
          change F.mem (F.toSystem.bd (F.locusAt F.origin (q ++ t)) (_)) (F.locusAt F.origin (q ++ t)) at h
          rw [← locusAt_append F F.origin q t]
          exact h
        · have hs' : ∀ b ∈ s, b = false := fun b hb => by
            have := hs b hb; cases b <;> (first | rfl | exact this)
          have h := F.bd_persists _ (locusAt_is_locus' F _ p F.origin_is_locus) s hs'
          conv at h => rw [← F.locusAt_eq_system (locusAt_is_locus' F _ p F.origin_is_locus)]
          change F.mem (F.toSystem.bd (F.locusAt F.origin p) (_)) (F.locusAt (F.locusAt F.origin p) s) at h
          rw [locusAt_append F F.origin p s]
          exact h

/--
markOf(cur) is in Complement(markOf cur) (from mark_persists with s=[false])
-/
theorem mark_in_complement (F : Observer) (cur : F.Obj) (hcur : F.toSystem.kind cur = .locus) :
    F.toSystem.mem (F.markOf cur) (F.cmpOf cur hcur) :=
        F.mark_persists cur hcur [false] (fun b hb => by cases hb with | head => rfl | tail _ h => exact nomatch h)

/--
Bd(cur) is in Complement(markOf cur) (from bd_persists with s=[false])
-/
theorem bd_in_complement (F : Observer) (cur : F.Obj) (hcur : F.toSystem.kind cur = .locus) :
    F.toSystem.mem (F.toSystem.bd cur hcur) (F.cmpOf cur hcur) :=
        F.bd_persists cur hcur [false] (fun b hb => by cases hb with | head => rfl | tail _ h => exact nomatch h)

/--
Bd(cur) is NOT in Indication(markOf cur)
-/
theorem bd_not_in_indication (F : Observer) (cur : F.Obj) (hcur : F.toSystem.kind cur = .locus) :
    ¬F.toSystem.mem (F.toSystem.bd cur hcur) (F.indOf cur hcur) :=
  fun h_contra =>
    F.ax3_separation (F.markOf cur) (F.markOf_kind cur hcur) cur (F.markOf_drawn cur hcur)
      (F.toSystem.bd cur hcur) ⟨h_contra, F.bd_in_complement cur hcur⟩

/-- Helper: markOf(locusAt cur p) is in either Indication or Complement of markOf cur (not = markOf cur when p ≠ []) -/
theorem mark_locusAt_in_child (F : Observer) (cur : F.Obj) (hcur : F.toSystem.kind cur = .locus)
    (b : Bool) (rest : List Bool) :
    let child := if b then F.indOf cur hcur
                 else F.cmpOf cur hcur
    F.toSystem.mem (F.markOf (F.locusAt cur (b :: rest))) child := by
  simp only
  have hmk : ∀ (r : F.Obj), F.toSystem.kind r = .locus → F.toSystem.mem (F.markOf r) r := by
    intro r hr
    exact F.mark_persists r hr [] (fun _ hb => nomatch hb)
  cases b
  all_goals rw [Observer.locusAt, dif_pos hcur]
  · apply locusAt_mem_subset F _ rest (F.toSystem.complement_is_locus _ _ _ _)
    exact hmk _ (locusAt_is_locus' F _ _ (F.toSystem.complement_is_locus _ _ _ _))
  · apply locusAt_mem_subset F _ rest (F.toSystem.indication_is_locus _ _)
    exact hmk _ (locusAt_is_locus' F _ _ (F.toSystem.indication_is_locus _ _))

/--
locusAt of a complement descent followed by false :: rest equals descending one more false step.
-/
private theorem complement_descent_false_step (F : Observer) (cur : F.Obj)
    (_hcur : F.toSystem.kind cur = .locus) (n : ℕ) (rest : List Bool) :
    F.locusAt (F.locusAt cur (List.replicate n false)) (false :: rest) =
    F.locusAt (F.locusAt cur (List.replicate (n + 1) false)) rest := by
  rw [← locusAt_append, ← locusAt_append]
  congr 1
  have h1 : List.replicate n false ++ [false] ++ rest = List.replicate (n + 1) false ++ rest :=
    congrArg (· ++ rest) (list_replicate_succ' false n).symm
  exact (list_append_assoc _ _ _).symm.trans h1

/--
markOf(cur) is in the complement of markOf(locusAt(cur, replicate n false)).
-/
private theorem markOf_in_replicate_complement (F : Observer) (cur : F.Obj)
    (hcur : F.toSystem.kind cur = .locus) (n : ℕ) :
    F.toSystem.mem (F.markOf cur)
      (F.toSystem.cmp (F.markOf (F.locusAt cur (List.replicate n false)))
        (F.markOf_kind _ (locusAt_is_locus' F cur _ hcur))
        (F.locusAt cur (List.replicate n false))
        (F.markOf_drawn _ (locusAt_is_locus' F cur _ hcur))) := by
  have h := F.mark_persists cur hcur (List.replicate (n + 1) false) (fun b hb => list_replicate_mem hb)
  rw [← F.locusAt_eq_system hcur] at h
  have heq : F.locusAt cur (List.replicate (n + 1) false) =
    F.locusAt (F.locusAt cur (List.replicate n false)) [false] := by
    rw [← locusAt_append, list_replicate_succ']
  rw [heq] at h
  have hloc := locusAt_is_locus F cur (List.replicate n false) hcur
  unfold Observer.locusAt at h
  rw [dif_pos hloc] at h
  exact h

/--
If markOf(cur) is in the indication child of locusAt(cur, replicate n false), contradiction.
-/
private theorem markOf_not_in_indication_descent (F : Observer) (cur : F.Obj)
    (hcur : F.toSystem.kind cur = .locus) (n : ℕ) :
    ¬F.toSystem.mem (F.markOf cur)
      (F.toSystem.ind (F.markOf (F.locusAt cur (List.replicate n false)))
        (F.markOf_kind _ (locusAt_is_locus' F cur _ hcur))) := by
          generalize_proofs at *;
          by_contra h_contra;
          have h_mark_in_complement : F.toSystem.mem (F.markOf cur) (F.toSystem.cmp (F.markOf (F.locusAt cur (List.replicate n false))) (by
          assumption) (F.locusAt cur (List.replicate n false)) (by
            exact F.markOf_drawn _ ( locusAt_is_locus' F cur _ hcur ))) := by
            apply markOf_in_replicate_complement F cur hcur n
          generalize_proofs at *;
          apply F.toSystem.ax3_separation;
          exact ⟨ h_contra, h_mark_in_complement ⟩

/--
Bd(cur) is in the complement of markOf(locusAt(cur, replicate n false)).
-/
private theorem bd_in_replicate_complement (F : Observer) (cur : F.Obj)
    (hcur : F.toSystem.kind cur = .locus) (n : ℕ) :
    F.toSystem.mem (F.toSystem.bd cur hcur)
      (F.toSystem.cmp (F.markOf (F.locusAt cur (List.replicate n false)))
        (F.markOf_kind _ (locusAt_is_locus' F cur _ hcur))
        (F.locusAt cur (List.replicate n false))
        (F.markOf_drawn _ (locusAt_is_locus' F cur _ hcur))) := by
  have h := F.bd_persists cur hcur (List.replicate (n + 1) false) (fun b hb => list_replicate_mem hb)
  rw [← F.locusAt_eq_system hcur] at h
  have heq : F.locusAt cur (List.replicate (n + 1) false) =
    F.locusAt (F.locusAt cur (List.replicate n false)) [false] := by
    rw [← locusAt_append, list_replicate_succ']
  rw [heq] at h
  have hloc := locusAt_is_locus F cur (List.replicate n false) hcur
  unfold Observer.locusAt at h
  rw [dif_pos hloc] at h
  exact h

/-- Same as markOf_not_in_indication_descent but for Bd. -/
private theorem bd_not_in_indication_descent (F : Observer) (cur : F.Obj)
    (hcur : F.toSystem.kind cur = .locus) (n : ℕ) :
    ¬F.toSystem.mem (F.toSystem.bd cur hcur)
      (F.toSystem.ind (F.markOf (F.locusAt cur (List.replicate n false)))
        (F.markOf_kind _ (locusAt_is_locus' F cur _ hcur))) := by
          generalize_proofs at *
          by_contra h_contra
          have h_bd_in_complement : F.toSystem.mem (F.toSystem.bd cur hcur) (F.toSystem.cmp (F.markOf (F.locusAt cur (List.replicate n false))) (by
          assumption) (F.locusAt cur (List.replicate n false)) (by
            exact F.markOf_drawn _ ( locusAt_is_locus' F cur _ hcur ))) := by
            apply bd_in_replicate_complement F cur hcur n
          generalize_proofs at *
          apply F.toSystem.ax3_separation
          exact ⟨ h_contra, h_bd_in_complement ⟩

/--
locusAt of the true child unfolds to locusAt of the indication.
-/
private theorem locusAt_true_child_eq (F : Observer) (cur : F.Obj)
    (hcur : F.toSystem.kind cur = .locus) (rest : List Bool) :
    F.locusAt cur (true :: rest) =
    F.locusAt (F.indOf cur hcur) rest := by
      exact dif_pos hcur

/--
markOf(cur) in a complement descent can only follow all-false paths.
    Parameterized by depth n of initial complement descent.
-/
theorem markOf_in_complement_descent_allFalse (F : Observer) (cur : F.Obj)
    (hcur : F.toSystem.kind cur = .locus) (n : ℕ) (q : List Bool) :
    F.toSystem.mem (F.markOf cur)
      (F.locusAt (F.locusAt cur (List.replicate n false)) q) →
    ∀ b ∈ q, b = false := by
  induction q generalizing n with
  | nil => intro _ b hb; cases hb
  | cons head tail ih =>
    cases head
    · intro h_mem b' hb'
      cases hb' with
      | head => rfl
      | tail _ hb' =>
        rw [complement_descent_false_step F cur hcur n tail] at h_mem
        exact ih (n + 1) h_mem b' hb'
    · intro h_mem
      rw [locusAt_true_child_eq F (F.locusAt cur (List.replicate n false))
        (locusAt_is_locus F cur _ hcur)] at h_mem
      exact absurd (locusAt_mem_subset F _ tail
        (F.toSystem.indication_is_locus _ _) _ h_mem)
        (markOf_not_in_indication_descent F cur hcur n)

/-- markOf cur can only be in locusAt(cur, q) when q is all-false (converse of mark_persists). -/
theorem markOf_mem_locusAt_allFalse (F : Observer) (cur : F.Obj)
    (hcur : F.toSystem.kind cur = .locus) (q : List Bool) :
    F.toSystem.mem (F.markOf cur) (F.locusAt cur q) →
    ∀ b ∈ q, b = false :=
  markOf_in_complement_descent_allFalse F cur hcur 0 q

/--
Bd(cur) in a complement descent can only follow all-false paths.
-/
theorem bd_in_complement_descent_allFalse (F : Observer) (cur : F.Obj)
    (hcur : F.toSystem.kind cur = .locus) (n : ℕ) (q : List Bool) :
    F.toSystem.mem (F.toSystem.bd cur hcur)
      (F.locusAt (F.locusAt cur (List.replicate n false)) q) →
    ∀ b ∈ q, b = false := by
  induction q generalizing n with
  | nil => intro _ b hb; cases hb
  | cons head tail ih =>
    cases head
    · intro h_mem b' hb'
      cases hb' with
      | head => rfl
      | tail _ hb' =>
        rw [complement_descent_false_step F cur hcur n tail] at h_mem
        exact ih (n + 1) h_mem b' hb'
    · intro h_mem
      rw [locusAt_true_child_eq F (F.locusAt cur (List.replicate n false))
        (locusAt_is_locus F cur _ hcur)] at h_mem
      exact absurd (locusAt_mem_subset F _ tail
        (F.toSystem.indication_is_locus _ _) _ h_mem)
        (bd_not_in_indication_descent F cur hcur n)

/-- Bd(cur) can only be in locusAt(cur, q) when q is all-false (converse of bd_persists). -/
theorem bd_mem_locusAt_allFalse (F : Observer) (cur : F.Obj)
    (hcur : F.toSystem.kind cur = .locus) (q : List Bool) :
    F.toSystem.mem (F.toSystem.bd cur hcur) (F.locusAt cur q) →
    ∀ b ∈ q, b = false :=
  bd_in_complement_descent_allFalse F cur hcur 0 q

/--
Visible is preserved when prepending matching bits
-/
theorem visible_cons_of_visible (b : Bool) (rest p' : List Bool) :
    Visible rest p' → Visible (b :: rest) (b :: p') := by
  intro h
  rcases h with ⟨t, ht⟩ | ⟨s, hs, hf⟩
  · exact Or.inl ⟨t, congrArg (b :: ·) ht⟩
  · exact Or.inr ⟨s, congrArg (b :: ·) hs, hf⟩

theorem visible_of_mark_mem_gen (F : Observer) (cur : F.Obj) (hcur : F.toSystem.kind cur = .locus)
    (p q : List Bool) :
    F.toSystem.mem (F.markOf (F.locusAt cur p)) (F.locusAt cur q) → Visible q p := by
  intro h
  induction q generalizing cur p with
  | nil => exact Or.inl ⟨p, rfl⟩
  | cons b q ih =>
    match p with
    | [] =>
      have hall := markOf_mem_locusAt_allFalse F cur hcur (b :: q) h
      exact Or.inr ⟨b :: q, rfl, hall⟩
    | b' :: p' =>
      cases b <;> cases b'
      · -- false, false: both go to Complement child
        have h_eq : F.locusAt cur (false :: q) =
          F.locusAt (F.cmpOf cur hcur) q := dif_pos hcur
        have h_eq2 : F.locusAt cur (false :: p') =
          F.locusAt (F.cmpOf cur hcur) p' := dif_pos hcur
        have h' : F.toSystem.mem (F.markOf (F.locusAt cur (false :: p')))
          (F.locusAt (F.cmpOf cur hcur) q) :=
          h_eq ▸ h
        have h'' : F.toSystem.mem (F.markOf (F.locusAt (F.cmpOf cur hcur) p'))
          (F.locusAt (F.cmpOf cur hcur) q) :=
          h_eq2 ▸ h'
        exact visible_cons_of_visible _ _ _ (ih _ (F.toSystem.complement_is_locus _ _ _ _) _ h'')
      · -- false, true: b=false, b'=true, b≠b'
        -- markOf(locusAt cur (true :: p')) is in locusAt cur (false :: q)
        -- By locusAt_mem_subset, it's in the false-child (Complement)
        -- But mark_locusAt_in_child says it's in the true-child (Indication)
        -- Contradiction via ax3_separation
        have h_in_comp : F.toSystem.mem (F.markOf (F.locusAt cur (true :: p')))
          (F.cmpOf cur hcur) := by
          have h_eq : F.locusAt cur (false :: q) =
            F.locusAt (F.cmpOf cur hcur) q := dif_pos hcur
          exact locusAt_mem_subset F _ q (F.toSystem.complement_is_locus _ _ _ _) _ (h_eq ▸ h)
        have h_in_ind : F.toSystem.mem (F.markOf (F.locusAt cur (true :: p')))
          (F.indOf cur hcur) :=
          mark_locusAt_in_child F cur hcur true p'
        exact absurd (And.intro h_in_ind h_in_comp)
          (F.toSystem.ax3_separation (F.markOf cur) (F.markOf_kind cur hcur) cur (F.markOf_drawn cur hcur) _)
      · -- true, false: b=true, b'=false
        have h_in_ind : F.toSystem.mem (F.markOf (F.locusAt cur (false :: p')))
          (F.indOf cur hcur) := by
          have h_eq : F.locusAt cur (true :: q) =
            F.locusAt (F.indOf cur hcur) q := dif_pos hcur
          exact locusAt_mem_subset F _ q (F.toSystem.indication_is_locus _ _) _ (h_eq ▸ h)
        have h_in_comp : F.toSystem.mem (F.markOf (F.locusAt cur (false :: p')))
          (F.cmpOf cur hcur) :=
          mark_locusAt_in_child F cur hcur false p'
        exact absurd (And.intro h_in_ind h_in_comp)
          (F.toSystem.ax3_separation (F.markOf cur) (F.markOf_kind cur hcur) cur (F.markOf_drawn cur hcur) _)
      · -- true, true: both go to Indication child
        have h_eq : F.locusAt cur (true :: q) =
          F.locusAt (F.indOf cur hcur) q := dif_pos hcur
        have h_eq2 : F.locusAt cur (true :: p') =
          F.locusAt (F.indOf cur hcur) p' := dif_pos hcur
        apply visible_cons_of_visible
        apply ih _ (F.toSystem.indication_is_locus _ _) _
        rw [← h_eq2, ← h_eq]
        exact h

/--
General visibility backward for boundaries.

Bd(locusAt(cur, b::p)) is in the b-child of cur (Indication if b=true, Complement if b=false).
-/
private theorem bd_locusAt_in_child (F : Observer) (cur : F.Obj) (hcur : F.toSystem.kind cur = .locus)
    (b : Bool) (p : List Bool) :
    F.toSystem.mem (F.toSystem.bd (F.locusAt cur (b :: p))
      (locusAt_is_locus' F cur (b :: p) hcur))
      (if b then F.indOf cur hcur
       else F.cmpOf cur hcur) := by
  have hloc := locusAt_is_locus' F cur (b :: p) hcur
  have h_bd := F.bd_persists (F.locusAt cur (b :: p)) hloc [] (fun _ h => nomatch h)
  -- h_bd : mem (toSystem.bd r hloc) (System.locusAt ... r hloc []) where r = locusAt cur (b :: p)
  -- System.locusAt ... r hloc [] = r definitionally
  -- So h_bd : mem (toSystem.bd r hloc) r
  cases b
  · -- false: need mem (Bd ...) (Complement ...)
    -- locusAt cur (false :: p) = locusAt (Complement ...) p by dif_pos hcur
    have h_eq : F.locusAt cur (false :: p) =
      F.locusAt (F.cmpOf cur hcur) p := dif_pos hcur
    -- Use Eq.mpr to rewrite only the container position, avoiding dependent type issues
    have h2 : F.toSystem.mem (F.toSystem.bd (F.locusAt cur (false :: p)) (hloc))
      (F.locusAt (F.cmpOf cur hcur) p) :=
      h_eq ▸ h_bd
    exact locusAt_mem_subset F _ p (F.toSystem.complement_is_locus _ _ _ _) _ h2
  · -- true: need mem (Bd ...) (Indication ...)
    have h_eq : F.locusAt cur (true :: p) =
      F.locusAt (F.indOf cur hcur) p := dif_pos hcur
    have h2 : F.toSystem.mem (F.toSystem.bd (F.locusAt cur (true :: p)) (hloc))
      (F.locusAt (F.indOf cur hcur) p) :=
      h_eq ▸ h_bd
    exact locusAt_mem_subset F _ p (F.toSystem.indication_is_locus _ _) _ h2

/-- Helper: rewriting the first argument inside Bd preserves membership -/
private theorem mem_bd_of_eq (F : Observer) {a b : F.Obj} {ha : F.toSystem.kind a = .locus}
    {c : F.Obj} (hab : a = b)
    (h : F.toSystem.mem (F.toSystem.bd a ha) c) : F.toSystem.mem (F.toSystem.bd b (hab ▸ ha)) c := by
  cases hab; exact h

theorem visible_of_bd_mem_gen (F : Observer) (cur : F.Obj) (hcur : F.toSystem.kind cur = .locus)
    (p q : List Bool) :
    F.toSystem.mem (F.toSystem.bd (F.locusAt cur p)
      (locusAt_is_locus' F cur p hcur)) (F.locusAt cur q) → Visible q p := by
  intro h
  induction q generalizing cur p with
  | nil => exact Or.inl ⟨p, rfl⟩
  | cons b q ih =>
    match p with
    | [] =>
      have hall := bd_mem_locusAt_allFalse F cur hcur (b :: q) h
      exact Or.inr ⟨b :: q, rfl, hall⟩
    | b' :: p' =>
      cases b <;> cases b'
      · -- false, false: both go to Complement child
        have h_eq : F.locusAt cur (false :: q) =
          F.locusAt (F.cmpOf cur hcur) q := dif_pos hcur
        have h_eq2 : F.locusAt cur (false :: p') =
          F.locusAt (F.cmpOf cur hcur) p' := dif_pos hcur
        have h' := h_eq ▸ h  -- rewrites container only
        have h'' := mem_bd_of_eq F h_eq2 h'
        exact visible_cons_of_visible _ _ _ (ih _ (F.toSystem.complement_is_locus _ _ _ _) _ h'')
      · -- false, true (mismatch): Bd is in Complement (from h) and in Indication (from bd_locusAt_in_child)
        have h_in_comp : F.toSystem.mem (F.toSystem.bd (F.locusAt cur (true :: p')) (locusAt_is_locus' F cur (true :: p') hcur))
          (F.cmpOf cur hcur) := by
          have h_eq : F.locusAt cur (false :: q) =
            F.locusAt (F.cmpOf cur hcur) q := dif_pos hcur
          exact locusAt_mem_subset F _ q (F.toSystem.complement_is_locus _ _ _ _) _ (h_eq ▸ h)
        have h_in_ind : F.toSystem.mem (F.toSystem.bd (F.locusAt cur (true :: p')) (locusAt_is_locus' F cur (true :: p') hcur))
          (F.indOf cur hcur) :=
          bd_locusAt_in_child F cur hcur true p'
        exact absurd (And.intro h_in_ind h_in_comp)
          (F.toSystem.ax3_separation (F.markOf cur) (F.markOf_kind cur hcur) cur (F.markOf_drawn cur hcur) _)
      · -- true, false (mismatch): Bd is in Indication (from h) and in Complement (from bd_locusAt_in_child)
        have h_in_ind : F.toSystem.mem (F.toSystem.bd (F.locusAt cur (false :: p')) (locusAt_is_locus' F cur (false :: p') hcur))
          (F.indOf cur hcur) := by
          have h_eq : F.locusAt cur (true :: q) =
            F.locusAt (F.indOf cur hcur) q := dif_pos hcur
          exact locusAt_mem_subset F _ q (F.toSystem.indication_is_locus _ _) _ (h_eq ▸ h)
        have h_in_comp : F.toSystem.mem (F.toSystem.bd (F.locusAt cur (false :: p')) (locusAt_is_locus' F cur (false :: p') hcur))
          (F.cmpOf cur hcur) :=
          bd_locusAt_in_child F cur hcur false p'
        exact absurd (And.intro h_in_ind h_in_comp)
          (F.toSystem.ax3_separation (F.markOf cur) (F.markOf_kind cur hcur) cur (F.markOf_drawn cur hcur) _)
      · -- true, true: both go to Indication child
        have h_eq : F.locusAt cur (true :: q) =
          F.locusAt (F.indOf cur hcur) q := dif_pos hcur
        have h_eq2 : F.locusAt cur (true :: p') =
          F.locusAt (F.indOf cur hcur) p' := dif_pos hcur
        have h' := h_eq ▸ h  -- rewrites container only
        have h'' := mem_bd_of_eq F h_eq2 h'
        exact visible_cons_of_visible _ _ _ (ih _ (F.toSystem.indication_is_locus _ _) _ h'')

theorem visible_of_mark_mem (F : Observer) (p q : List Bool) :
    F.toSystem.mem (F.markOf (F.locusAt F.origin p)) (F.locusAt F.origin q) → Visible q p :=
  F.visible_of_mark_mem_gen F.origin F.origin_is_locus p q

theorem visible_of_bd_mem (F : Observer) (p q : List Bool) :
    F.toSystem.mem (F.toSystem.bd (F.locusAt F.origin p)
      (locusAt_is_locus' F F.origin p F.origin_is_locus)) (F.locusAt F.origin q) → Visible q p :=
  F.visible_of_bd_mem_gen F.origin F.origin_is_locus p q

theorem obsMap_mark_mem (F : Observer) (p q : List Bool) :
    Visible q p ↔ F.toSystem.mem (F.markOf (F.locusAt F.origin p)) (F.locusAt F.origin q) :=
  ⟨F.mark_mem_of_visible p q, F.visible_of_mark_mem p q⟩

theorem obsMap_bd_mem (F : Observer) (p q : List Bool) :
    Visible q p ↔ F.toSystem.mem (F.toSystem.bd (F.locusAt F.origin p)
      (locusAt_is_locus' F F.origin p F.origin_is_locus)) (F.locusAt F.origin q) :=
  ⟨F.bd_mem_of_visible p q, F.visible_of_bd_mem p q⟩

/-- Helper: non-locus containers have no members via obsMap -/
private theorem obsMap_not_mem_non_locus (F : Observer) (a b : InfObj)
    (hb : infKind b ≠ .locus) : ¬F.toSystem.mem (F.obsMap a) (F.obsMap b) :=
  fun h => hb ((F.obsMap_kind b).symm.trans (F.mem_kind _ _ h).1)

theorem obsMap_mem (F : Observer) (a b : InfObj) :
    infMem a b ↔ F.toSystem.mem (F.obsMap a) (F.obsMap b) := by
  cases a <;> cases b
  -- Cases where b is not a locus: infMem is False, mem into non-locus is impossible
  case ground.ground => exact ⟨False.elim, fun h => absurd h (obsMap_not_mem_non_locus F _ _ nofun)⟩
  case ground.mark q => exact ⟨False.elim, fun h => absurd h (obsMap_not_mem_non_locus F _ _ nofun)⟩
  case ground.boundary q => exact ⟨False.elim, fun h => absurd h (obsMap_not_mem_non_locus F _ _ nofun)⟩
  case locus.ground p => exact ⟨False.elim, fun h => absurd h (obsMap_not_mem_non_locus F _ _ nofun)⟩
  case locus.mark p q => exact ⟨False.elim, fun h => absurd h (obsMap_not_mem_non_locus F _ _ nofun)⟩
  case locus.boundary p q => exact ⟨False.elim, fun h => absurd h (obsMap_not_mem_non_locus F _ _ nofun)⟩
  case mark.ground p => exact ⟨False.elim, fun h => absurd h (obsMap_not_mem_non_locus F _ _ nofun)⟩
  case mark.mark p q => exact ⟨False.elim, fun h => absurd h (obsMap_not_mem_non_locus F _ _ nofun)⟩
  case mark.boundary p q => exact ⟨False.elim, fun h => absurd h (obsMap_not_mem_non_locus F _ _ nofun)⟩
  case boundary.ground p => exact ⟨False.elim, fun h => absurd h (obsMap_not_mem_non_locus F _ _ nofun)⟩
  case boundary.mark p q => exact ⟨False.elim, fun h => absurd h (obsMap_not_mem_non_locus F _ _ nofun)⟩
  case boundary.boundary p q => exact ⟨False.elim, fun h => absurd h (obsMap_not_mem_non_locus F _ _ nofun)⟩
  -- a = locus, b = locus: infMem is False, locus kind can't be a member
  case locus.locus p q =>
    exact ⟨False.elim, fun h => (F.mem_kind _ _ h).2 (F.obsMap_kind (.locus p))⟩
  -- ground.locus: infMem .ground (.locus q) = ∀ b ∈ q, b = true
  case ground.locus q =>
    exact (F.ground_determined q).symm
  -- mark.locus: infMem (.mark p) (.locus q) = Visible q p
  case mark.locus p q =>
    exact obsMap_mark_mem F p q
  -- boundary.locus: infMem (.boundary p) (.locus q) = Visible q p
  case boundary.locus p q =>
    exact obsMap_bd_mem F p q


end OU.Observer

namespace Continuum

open OUDiscrete OU Continuum

/-- If all of p are true, then all of p ++ [true] are true. -/
private theorem all_true_append_true_preserved (p : List Bool)
    (hp : ∀ b ∈ p, b = true) : ∀ b ∈ p ++ [true], b = true := by
  intro b hb
  induction p with
  | nil =>
    cases hb with
    | head => rfl
    | tail _ h => nomatch h
  | cons _ _ ih =>
    cases hb with
    | head => exact hp b (List.Mem.head _)
    | tail _ h => exact ih (fun b hb => hp b (List.Mem.tail _ hb)) h

def infMarkOf : InfObj → InfObj
  | .locus p => .mark p
  | .ground => .mark []
  | .mark _ => .mark []
  | .boundary _ => .mark []

theorem infMarkOf_kind : ∀ r, infKind r = .locus → infKind (infMarkOf r) = .mark := by
  intro r hr; cases r with
  | locus _ => rfl
  | ground | mark _ | boundary _ => exact absurd hr nofun

theorem infMarkOf_drawn : ∀ r, infKind r = .locus → infDrawnIn (infMarkOf r) r := by
  intro r hr; cases r with
  | locus _ => exact rfl
  | ground | mark _ | boundary _ => exact absurd hr nofun

theorem infLocusAt_locus (p : List Bool) (s : List Bool) :
    infModel.locusAt infMarkOf infMarkOf_kind infMarkOf_drawn (.locus p) (by rfl) s = .locus (p ++ s) := by
  induction s generalizing p with
  | nil => exact congrArg InfObj.locus (list_append_nil p).symm
  | cons b rest ih =>
    unfold System.locusAt
    cases b
    · show infModel.locusAt infMarkOf infMarkOf_kind infMarkOf_drawn (.locus (p ++ [false])) _ rest = .locus (p ++ false :: rest)
      rw [ih (p ++ [false]), list_append_assoc]; rfl
    · show infModel.locusAt infMarkOf infMarkOf_kind infMarkOf_drawn (.locus (p ++ [true])) _ rest = .locus (p ++ true :: rest)
      rw [ih (p ++ [true]), list_append_assoc]; rfl

private theorem reachable_locus_step (pre : List Bool) (b : Bool)
    (h : Reachable infModel infMarkOf (InfObj.locus pre)) :
    Reachable infModel infMarkOf (InfObj.locus (pre ++ [b])) := by
  cases b with
  | true =>
    exact Reachable.indication (S := infModel) (markOf := infMarkOf) (InfObj.locus pre) h rfl rfl
  | false =>
    exact Reachable.complement (S := infModel) (markOf := infMarkOf) (InfObj.locus pre) h rfl rfl rfl

private theorem reachable_locus_aux (pre suf : List Bool)
    (h : Reachable infModel infMarkOf (InfObj.locus pre)) :
    Reachable infModel infMarkOf (InfObj.locus (pre ++ suf)) := by
  induction suf generalizing pre with
  | nil =>
    have : pre ++ [] = pre := list_append_nil pre
    rw [this]
    exact h
  | cons b rest ih =>
    have : pre ++ b :: rest = (pre ++ [b]) ++ rest := (list_append_assoc pre [b] rest).symm
    rw [this]
    exact ih (pre ++ [b]) (reachable_locus_step pre b h)

private theorem reachable_locus (p : List Bool) :
    Reachable infModel infMarkOf (InfObj.locus p) :=
  reachable_locus_aux [] p Reachable.ofOrigin

def infObserver : OU.Observer where
  toSystem := infModel
  markOf := infMarkOf
  markOf_kind := infMarkOf_kind
  markOf_drawn := infMarkOf_drawn
  markOf_unique := by
    intro r c hd
    cases c with
    | mark p =>
      cases r with
      | locus q => exact congrArg InfObj.mark hd
      | ground | mark _ | boundary _ => nomatch hd
    | ground | locus _ | boundary _ =>
      cases r <;> nomatch hd
  ground := InfObj.ground
  ground_kind := rfl
  groundUnique := by
    intro g hg; cases g with
    | ground => rfl
    | locus _ | mark _ | boundary _ => nomatch hg
  indication_grounded := by
    intro r hr ⟨x, hxk, hxm⟩
    cases r with
    | ground | mark _ | boundary _ => nomatch hr
    | locus p =>
      cases x with
      | ground =>
        exact ⟨InfObj.ground, rfl, all_true_append_true_preserved p hxm⟩
      | locus _ | mark _ | boundary _ => nomatch hxk
  mem_kind := by
    intro x r h
    cases r with
    | ground | mark _ | boundary _ => nomatch h
    | locus p =>
      exact ⟨rfl, by cases x with
        | locus _ => nomatch h
        | ground | mark _ | boundary _ => intro hk; nomatch hk⟩
  identity := by apply observer_identity
  directionality := by
    intro r hr ⟨x, hx⟩
    exact ⟨x, hx, fun y hy hr' => by
      cases r with
      | ground | mark _ | boundary _ => nomatch hr
      | locus p =>
        cases x with
        | locus _ => nomatch hx
        | ground => nomatch hy
        | mark _ => nomatch hy
        | boundary _ => nomatch hy⟩
  bd_injective := by
    intro A B hA hB h
    cases A with
    | locus p =>
      cases B with
      | locus q => exact congrArg InfObj.locus (InfObj.boundary.inj h)
      | ground | mark _ | boundary _ => nomatch hB
    | ground | mark _ | boundary _ => nomatch hA
  mark_persists := by
    intro r hr s hs
    cases r with
    | ground | mark _ | boundary _ => nomatch hr
    | locus p =>
      rw [infLocusAt_locus]
      exact Or.inr ⟨s, rfl, hs⟩
  bd_persists := by
    intro r hr s hs
    cases r with
    | ground | mark _ | boundary _ => nomatch hr
    | locus p =>
      rw [infLocusAt_locus]
      exact Or.inr ⟨s, rfl, hs⟩
  generated := by
    intro x
    cases x with
    | ground => exact Reachable.ground (S := infModel) (markOf := infMarkOf) InfObj.ground rfl
    | locus p => exact reachable_locus p
    | mark p => exact Reachable.mark (S := infModel) (markOf := infMarkOf) (InfObj.locus p) (reachable_locus p) rfl
    | boundary p => exact Reachable.boundary (S := infModel) (markOf := infMarkOf) (InfObj.locus p) (reachable_locus p) rfl

theorem observer_categoricity (F : OU.Observer) :
    Function.Bijective F.obsMap ∧
    (∀ x, F.toSystem.kind (F.obsMap x) = infKind x) ∧
    (∀ p, F.obsMap (.locus (p ++ [true])) =
      F.toSystem.ind (F.obsMap (.mark p)) (by
        exact F.obsMap_kind (.mark p))) ∧
    (∀ p, F.obsMap (.locus (p ++ [false])) =
      F.toSystem.cmp (F.obsMap (.mark p)) (by
        exact F.obsMap_kind (.mark p)) (F.obsMap (.locus p)) (by
          convert F.markOf_drawn _ _ using 1;
          exact OU.Observer.locusAt_is_locus' F F.origin p F.origin_is_locus)) ∧
    (∀ p, F.obsMap (.boundary p) =
      F.toSystem.bd (F.obsMap (.locus p)) (by
        exact F.locusAt_is_locus _ _ F.origin_is_locus)) ∧
    (∀ a b, infMem a b ↔ F.toSystem.mem (F.obsMap a) (F.obsMap b)) := by
      exact ⟨⟨F.obsMap_injective, F.obsMap_surjective⟩,
             F.obsMap_kind, F.obsMap_Indication, F.obsMap_Complement,
             F.obsMap_Bd, F.obsMap_mem⟩

private theorem not_desc_replicate : ∀ (q : List Bool),
    ¬∃ t, q = List.replicate (q.length + 1) true ++ t
  | [] => fun ⟨_, h⟩ => nomatch h
  | _ :: q' => fun ⟨t, h⟩ =>
    not_desc_replicate q' ⟨t, (List.cons.inj h).2⟩

private theorem not_ext_replicate : ∀ (q : List Bool),
    ¬(∃ s, List.replicate (q.length + 1) true = q ++ s ∧ ∀ b ∈ s, b = false)
  | [] => fun ⟨_, h, haf⟩ => by
    cases h
    exact absurd (haf true (List.Mem.head _)) (by decide)
  | _ :: q' => fun ⟨s, h, haf⟩ =>
    not_ext_replicate q' ⟨s, (List.cons.inj h).2, haf⟩

private theorem not_visible_replicate_succ_length (q : List Bool) :
    ¬Visible (List.replicate (q.length + 1) true) q := by
  intro hv
  unfold Visible at hv
  rcases hv with ⟨t, ht⟩ | ⟨s, hs, haf⟩
  · exact not_desc_replicate q ⟨t, ht⟩
  · exact not_ext_replicate q ⟨s, hs, haf⟩

theorem ground_essential :
    ∀ x : InfObj,
      (∀ n : ℕ, infMem x (.locus (List.replicate n true))) ↔
      x = .ground := by
  intro x
  cases x with
  | ground =>
    constructor
    · intro _; rfl
    · intro _ n b hb; exact list_replicate_mem hb
  | locus q =>
    constructor
    · intro h; exact absurd (h 0) id
    · intro h; cases h
  | mark q =>
    constructor
    · intro h; exact absurd (h (q.length + 1)) (not_visible_replicate_succ_length q)
    · intro h; cases h
  | boundary q =>
    constructor
    · intro h; exact absurd (h (q.length + 1)) (not_visible_replicate_succ_length q)
    · intro h; cases h

-- ════════════════════════════════════════════════════════════════
-- Part 9: Distribution Summary
-- ════════════════════════════════════════════════════════════════

/-! ## The 3-1-3 Distribution — Summary

  **The observer's side of the membrane (the observer)** — 3 axioms proved constructively:
    1. Identity           (`observer_identity`)               = ZFC Extensionality
    2. Inexhaustibility   (`observer_inexhaustibility`)  = ZFC Infinity
    3. Directionality     (`observer_directionality`)    = ZFC Regularity

  **The membrane (the passage)** — 1 axiom:
    4. Choice = lossy binary projection ℝ → List Bool
       Non-injective at every finite depth (`membrane_not_injective`).
       No finite inverse exists (`membrane_no_inverse`).
       Exact only in the infinite limit (`membrane_asymptotic_return`).

  **Across the membrane (the continuum)** — 3 irreducible axioms:
    5. Totality   = Power Set    (`ContinuumAcross.totality`)
    6. Closure    = Replacement   (`ContinuumAcross.closure`)
    7. Flattening = Union         (`ContinuumAcross.flattening`)

  **Void is not an axiom of the continuum.** It is a constraint on the
  embedding from the observer:
    • `void_locus : ObserverLocus` — the observer's void locus
    • `void_empty : ∀ x, ¬Mem x (embed void_locus)` — its image has no members
  The observer already has the void. Distinction guarantees it. The
  embedding carries void across the membrane. The continuum inherits
  emptiness from the observer rather than asserting it independently.

  **The irreducible axiom fields across the membrane are three:
  Totality, Closure, Flattening. The distribution is 3-1-3.**

  **Derived axioms** (theorems, not fields):
    • Null        (`null`)         — immediate from void_empty
    • Separation  (`separation`)   — from Closure + Flattening + embedded void
    • Singleton   (`singleton_exists`) — from Totality applied to ∅
    • Two-element set (`two_element_set_exists`) — from Totality applied twice
    • Pairing     (`pairing`)      — from Closure + two-element set

  **Bridge axiom**:
    • Identity (= ZFC Extensionality) — the observer's axiom. It persists
      across the membrane, because the observer's identification is
      the continuum's self-registration. Proved on the observer's side
      as `observer_identity`. Counted once.

  **Total irreducible axioms: 7**
    3 (observer) + 1 (membrane) + 3 (continuum) = 7

  **The nine ZFC axioms recovered**:
    1. Extensionality  — the observer's Identity, reaching across the membrane
    2. Null            — from embedded void (crosses the membrane)
    3. Pairing         — derived theorem
    4. Union           — Flattening (field across the membrane)
    5. Power Set       — Totality (field across the membrane)
    6. Separation      — derived theorem
    7. Replacement     — Closure (field across the membrane)
    8. Infinity        — proved on the observer's side as Inexhaustibility
    9. Regularity      — proved on the observer's side as Directionality
    + Choice           — the membrane itself -/

/-
  Axiom ∞:



  Not reachable. Not a completion. No final Collection, no terminal set.
  The membrane converges here, but convergence is not arrival.
  Axiom 0 is all that remains when all is removed.
  Here we encounter all that remains when all is exhausted.
  Both are the essence that no act of distinction can touch.
-/

end Continuum
