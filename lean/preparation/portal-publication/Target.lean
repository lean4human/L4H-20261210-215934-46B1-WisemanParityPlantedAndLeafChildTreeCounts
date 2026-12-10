import Mathlib

def wishpool_target_prop : Prop :=
  let Tree (n : ℕ) :=
    {data : (Fin n → Fin n) × Fin n //
      data.1 data.2 = data.2 ∧ ∀ v : Fin n, ∃ k : ℕ, (data.1^[k]) v = data.2}
  let parent (n : ℕ) (T : Tree n) : Fin n → Fin n := T.val.1
  let root (n : ℕ) (T : Tree n) : Fin n := T.val.2
  let rootedIso (n : ℕ) (T U : Tree n) : Prop :=
    ∃ e : Equiv.Perm (Fin n),
      e (root n T) = root n U ∧ ∀ v, e (parent n T v) = parent n U (e v)
  let treeSetoid (n : ℕ) : Setoid (Tree n) :=
    { r := rootedIso n
      iseqv := by
        constructor
        · intro T
          exact ⟨Equiv.refl _, rfl, fun _ => rfl⟩
        · intro T U h
          change rootedIso n T U at h
          obtain ⟨e, hr, hp⟩ := h
          refine ⟨e.symm, e.symm_apply_eq.mpr hr.symm, ?_⟩
          intro v
          apply e.injective
          calc
            e (e.symm (parent n U v)) = parent n U v := e.apply_symm_apply _
            _ = parent n U (e (e.symm v)) :=
              congrArg (parent n U) (e.apply_symm_apply v).symm
            _ = e (parent n T (e.symm v)) := (hp (e.symm v)).symm
        · intro T U S hTU hUS
          change rootedIso n T U at hTU
          change rootedIso n U S at hUS
          obtain ⟨e, heRoot, heParent⟩ := hTU
          obtain ⟨f, hfRoot, hfParent⟩ := hUS
          refine ⟨e.trans f, ?_, ?_⟩
          · exact (congrArg f heRoot).trans hfRoot
          · intro v
            exact (congrArg f (heParent v)).trans (hfParent (e v)) }
  let child (n : ℕ) (T : Tree n) (v u : Fin n) : Prop :=
    v ≠ root n T ∧ parent n T v = u
  let internal (n : ℕ) (T : Tree n) (u : Fin n) : Prop :=
    ∃ v, child n T v u
  let evenDepth (n : ℕ) (T : Tree n) (v : Fin n) : Prop :=
    ∃ k : ℕ, Even k ∧ ((parent n T)^[k]) v = root n T ∧
      ∀ j : ℕ, j < k → ((parent n T)^[j]) v ≠ root n T
  let literalPlanted (n : ℕ) (T : Tree n) : Prop :=
    (∃! v, child n T v (root n T)) ∧
      ∀ u, u ≠ root n T → evenDepth n T u → internal n T u →
        ∃! v, child n T v u
  let normalizedParity (n : ℕ) (T : Tree n) : Prop :=
    ∀ u, evenDepth n T u → ∀ v w, child n T v u → child n T w u → v = w
  let leafChild (n : ℕ) (T : Tree n) : Prop :=
    ∀ u, internal n T u → ∃ v, child n T v u ∧ ¬ internal n T v
  let count (n : ℕ) (valid : Tree n → Prop) : ℕ :=
    Nat.card {q : Quotient (treeSetoid n) //
      ∃ T : Tree n, valid T ∧ Quotient.mk (treeSetoid n) T = q}
  let plantedCount (n : ℕ) : ℕ := count n (literalPlanted n)
  let normalizedCount (n : ℕ) : ℕ := count n (normalizedParity n)
  let leafChildCount (n : ℕ) : ℕ := count n (leafChild n)
  (∀ n : ℕ, 2 ≤ n → plantedCount n = leafChildCount n) ∧
  (plantedCount 1 = 0 ∧ normalizedCount 1 = 1 ∧ leafChildCount 1 = 1) ∧
  (∀ n : ℕ, 0 < n → normalizedCount n = leafChildCount n)
