-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.UnorderedTrees.A007562

open D5.S3.Combinatorics.UnorderedTrees

-- These aliases expose the frozen proposition's local definitions for transport.
private abbrev FrozenTree (n : ℕ) :=
  {data : (Fin n → Fin n) × Fin n //
    data.1 data.2 = data.2 ∧ ∀ v : Fin n, ∃ k : ℕ, (data.1^[k]) v = data.2}

private abbrev frozenParent {n : ℕ} (T : FrozenTree n) : Fin n → Fin n := T.val.1
private abbrev frozenRoot {n : ℕ} (T : FrozenTree n) : Fin n := T.val.2

private abbrev FrozenIso {n : ℕ} (T U : FrozenTree n) : Prop :=
  ∃ e : Equiv.Perm (Fin n),
    e (frozenRoot T) = frozenRoot U ∧
      ∀ v, e (frozenParent T v) = frozenParent U (e v)

private def treeEquiv (n : ℕ) : FrozenTree n ≃ ParentTree.Tree (Fin n) where
  toFun T := ⟨frozenParent T, frozenRoot T, T.property.1, T.property.2⟩
  invFun T := ⟨(T.parent, T.root), T.fixed_root, T.reaches⟩
  left_inv := by
    rintro ⟨⟨parent, root⟩, h⟩
    rfl
  right_inv := by
    intro T
    cases T
    rfl

private theorem frozenIso_iff {n : ℕ} (T U : FrozenTree n) :
    FrozenIso T U ↔ Nonempty (ParentTree.Iso (treeEquiv n T) (treeEquiv n U)) := by
  constructor
  · rintro ⟨e, hr, hp⟩
    exact ⟨⟨e, hr, hp⟩⟩
  · rintro ⟨e⟩
    exact ⟨e.equiv, e.root_eq, e.parent_eq⟩

private def frozenSetoid (n : ℕ) : Setoid (FrozenTree n) where
  r := FrozenIso
  iseqv := by
    constructor
    · intro T
      exact ⟨Equiv.refl _, rfl, fun _ => rfl⟩
    · intro T U h
      obtain ⟨e⟩ := (frozenIso_iff T U).mp h
      exact (frozenIso_iff U T).mpr ⟨e.symm⟩
    · intro T U S hTU hUS
      obtain ⟨e⟩ := (frozenIso_iff T U).mp hTU
      obtain ⟨f⟩ := (frozenIso_iff U S).mp hUS
      exact (frozenIso_iff T S).mpr ⟨e.trans f⟩

private theorem quotientRelation_iff {n : ℕ} (T U : FrozenTree n) :
    (frozenSetoid n).r T U ↔ (ParentTree.treeSetoid n).r (treeEquiv n T) (treeEquiv n U) :=
  (frozenIso_iff T U).trans (ParentTree.code_eq_iff_iso (treeEquiv n T) (treeEquiv n U)).symm

private def toUpstreamClass (n : ℕ) : Quotient (frozenSetoid n) → ParentTree.TreeClass n :=
  Quotient.map (treeEquiv n) (fun T U h => (quotientRelation_iff T U).mp h)

private noncomputable def quotientEquiv (n : ℕ) :
    Quotient (frozenSetoid n) ≃ ParentTree.TreeClass n := by
  refine Equiv.ofBijective (toUpstreamClass n) ⟨?_, ?_⟩
  · intro q r
    refine Quotient.inductionOn₂ q r ?_
    intro T U h
    change Quotient.mk (ParentTree.treeSetoid n) (treeEquiv n T) =
      Quotient.mk (ParentTree.treeSetoid n) (treeEquiv n U) at h
    exact Quotient.sound (s := frozenSetoid n)
      ((quotientRelation_iff T U).mpr (Quotient.exact (s := ParentTree.treeSetoid n) h))
  · intro q
    refine Quotient.inductionOn q ?_
    intro T
    refine ⟨Quotient.mk (frozenSetoid n) ((treeEquiv n).symm T), ?_⟩
    change Quotient.mk (ParentTree.treeSetoid n) (treeEquiv n ((treeEquiv n).symm T)) =
      Quotient.mk (ParentTree.treeSetoid n) T
    rw [Equiv.apply_symm_apply]

private abbrev FrozenChild {n : ℕ} (T : FrozenTree n) (v u : Fin n) : Prop :=
  v ≠ frozenRoot T ∧ frozenParent T v = u

private abbrev FrozenInternal {n : ℕ} (T : FrozenTree n) (u : Fin n) : Prop :=
  ∃ v, FrozenChild T v u

private abbrev FrozenEvenDepth {n : ℕ} (T : FrozenTree n) (v : Fin n) : Prop :=
  ∃ k : ℕ, Even k ∧ ((frozenParent T)^[k]) v = frozenRoot T ∧
    ∀ j : ℕ, j < k → ((frozenParent T)^[j]) v ≠ frozenRoot T

private theorem evenDepth_iff {n : ℕ} (T : FrozenTree n) (v : Fin n) :
    FrozenEvenDepth T v ↔ Even (ParentTree.depth (treeEquiv n T) v) := by
  constructor
  · rintro ⟨k, he, hk, hfirst⟩
    have hle : ParentTree.depth (treeEquiv n T) v ≤ k :=
      ParentTree.depth_le (treeEquiv n T) hk
    have hge : k ≤ ParentTree.depth (treeEquiv n T) v := by
      apply le_of_not_gt
      intro hlt
      exact hfirst _ hlt (ParentTree.reaches_depth (treeEquiv n T) v)
    rwa [Nat.le_antisymm hle hge]
  · intro he
    refine ⟨ParentTree.depth (treeEquiv n T) v, he,
      ParentTree.reaches_depth (treeEquiv n T) v, ?_⟩
    intro j hj hreach
    exact (not_le_of_gt hj) (ParentTree.depth_le (treeEquiv n T) (v := v) (k := j) hreach)

private abbrev FrozenPlanted {n : ℕ} (T : FrozenTree n) : Prop :=
  (∃! v, FrozenChild T v (frozenRoot T)) ∧
    ∀ u, u ≠ frozenRoot T → FrozenEvenDepth T u → FrozenInternal T u →
      ∃! v, FrozenChild T v u

private abbrev FrozenParity {n : ℕ} (T : FrozenTree n) : Prop :=
  ∀ u, FrozenEvenDepth T u → ∀ v w, FrozenChild T v u → FrozenChild T w u → v = w

private abbrev FrozenLeafChild {n : ℕ} (T : FrozenTree n) : Prop :=
  ∀ u, FrozenInternal T u → ∃ v, FrozenChild T v u ∧ ¬ FrozenInternal T v

private theorem planted_iff {n : ℕ} (T : FrozenTree n) :
    FrozenPlanted T ↔ A007562.Planted (treeEquiv n T) := by
  constructor
  · rintro ⟨hr, h⟩
    exact ⟨hr, fun u hu he hi => h u hu ((evenDepth_iff T u).mpr he) hi⟩
  · rintro ⟨hr, h⟩
    exact ⟨hr, fun u hu he hi => h u hu ((evenDepth_iff T u).mp he) hi⟩

private theorem parity_iff {n : ℕ} (T : FrozenTree n) :
    FrozenParity T ↔ A007562.ParityTree (treeEquiv n T) := by
  constructor
  · intro h u he v w hv hw
    exact h u ((evenDepth_iff T u).mpr he) v w hv hw
  · intro h u he v w hv hw
    exact h u ((evenDepth_iff T u).mp he) v w hv hw

private theorem leafChild_iff {n : ℕ} (T : FrozenTree n) :
    FrozenLeafChild T ↔ A007562.LeafChildTree (treeEquiv n T) :=
  Iff.rfl

private abbrev FrozenClass (n : ℕ) (P : FrozenTree n → Prop) :=
  {q : Quotient (frozenSetoid n) // ∃ T : FrozenTree n, P T ∧ Quotient.mk (frozenSetoid n) T = q}

private noncomputable def eligibleClassEquiv (n : ℕ) (P : FrozenTree n → Prop)
    (Q : ParentTree.TreeClass n → Prop)
    (on_mk : ∀ T : FrozenTree n,
      Q (Quotient.mk (ParentTree.treeSetoid n) (treeEquiv n T)) ↔ P T) :
    FrozenClass n P ≃ {q : ParentTree.TreeClass n // Q q} := by
  refine (quotientEquiv n).subtypeEquiv ?_
  intro q
  constructor
  · rintro ⟨T, hT, hq⟩
    rw [← hq]
    exact (on_mk T).mpr hT
  · refine Quotient.inductionOn q ?_
    intro T hT
    exact ⟨T, (on_mk T).mp hT, rfl⟩

private noncomputable def frozenCount (n : ℕ) (P : FrozenTree n → Prop) : ℕ :=
  Nat.card (FrozenClass n P)

private theorem plantedCount_eq (n : ℕ) :
    frozenCount n FrozenPlanted = A007562.plantedCount n := by
  unfold frozenCount A007562.plantedCount A007562.PlantedClass
  refine Nat.card_congr (eligibleClassEquiv n FrozenPlanted _ ?_)
  intro T
  exact (planted_iff T).symm

private theorem normalizedCount_eq (n : ℕ) :
    frozenCount n FrozenParity = A007562.normalizedCount n := by
  unfold frozenCount A007562.normalizedCount A007562.ParityClass
  refine Nat.card_congr (eligibleClassEquiv n FrozenParity _ ?_)
  intro T
  exact (parity_iff T).symm

private theorem leafChildCount_eq (n : ℕ) :
    frozenCount n FrozenLeafChild = A007562.leafChildCount n := by
  unfold frozenCount A007562.leafChildCount A007562.LeafChildClass
  refine Nat.card_congr (eligibleClassEquiv n FrozenLeafChild _ ?_)
  intro T
  exact (leafChild_iff T).symm

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  change
    (∀ n : ℕ, 2 ≤ n → frozenCount n FrozenPlanted = frozenCount n FrozenLeafChild) ∧
    (frozenCount 1 FrozenPlanted = 0 ∧ frozenCount 1 FrozenParity = 1 ∧
      frozenCount 1 FrozenLeafChild = 1) ∧
    (∀ n : ℕ, 0 < n → frozenCount n FrozenParity = frozenCount n FrozenLeafChild)
  simpa only [plantedCount_eq, normalizedCount_eq, leafChildCount_eq] using A007562.result
