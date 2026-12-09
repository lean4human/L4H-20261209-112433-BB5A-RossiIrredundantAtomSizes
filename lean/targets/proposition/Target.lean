import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Atoms
import Mathlib.Order.Hom.WithTopBot

open Finset

/-- The proper cumulative cuts of an ordered partition of the labels. -/
structure RossiSpectrum.CutChain (n : ℕ) where
  cuts : Finset (Finset (Fin n))
  proper : ∀ c ∈ cuts, 0 < c.card ∧ c.card < n
  comparable : ∀ c ∈ cuts, ∀ d ∈ cuts, c ⊆ d ∨ d ⊆ c

private theorem rossiSpectrum_cuts_injective {n : ℕ} :
    Function.Injective (@RossiSpectrum.CutChain.cuts n) := by
  intro x y h
  cases x
  cases y
  cases h
  rfl

instance {n : ℕ} : PartialOrder (RossiSpectrum.CutChain n) where
  le x y := y.cuts ⊆ x.cuts
  le_refl _ := Subset.rfl
  le_trans _ _ _ hxy hyz := Subset.trans hyz hxy
  le_antisymm _ _ hxy hyx := rossiSpectrum_cuts_injective (Subset.antisymm hyx hxy)

/-- The faces, with an extra bottom for the empty face. -/
abbrev RossiSpectrum.Face (n : ℕ) := WithBot (RossiSpectrum.CutChain n)

private def rossiSpectrum_join {n : ℕ} : RossiSpectrum.Face n → RossiSpectrum.Face n →
    RossiSpectrum.Face n
  | none, y => y
  | some x, none => ↑x
  | some x, some y => ↑({
      cuts := x.cuts ∩ y.cuts
      proper := fun c hc => x.proper c (mem_inter.mp hc).1
      comparable := fun c hc d hd => x.comparable c (mem_inter.mp hc).1 d (mem_inter.mp hd).1
    } : RossiSpectrum.CutChain n)

private theorem rossiSpectrum_coe_le {n : ℕ} {x y : RossiSpectrum.CutChain n} :
    (x : RossiSpectrum.Face n) ≤ (y : RossiSpectrum.Face n) ↔ y.cuts ⊆ x.cuts :=
  WithBot.coe_le_coe

private theorem rossiSpectrum_join_lub {n : ℕ} (x y : RossiSpectrum.Face n) :
    IsLUB {x, y} (rossiSpectrum_join x y) := by
  suffices h : (x ≤ rossiSpectrum_join x y ∧ y ≤ rossiSpectrum_join x y) ∧
      (∀ z : RossiSpectrum.Face n, x ≤ z ∧ y ≤ z → rossiSpectrum_join x y ≤ z) by
    simpa only [IsLUB, IsLeast, upperBounds, lowerBounds, Set.mem_ofPred_eq,
      Set.forall_mem_insert, Set.forall_mem_singleton] using h
  cases x using WithBot.recBotCoe
  · exact ⟨⟨bot_le, le_rfl⟩, fun _ hz => hz.2⟩
  rename_i x
  cases y using WithBot.recBotCoe
  · exact ⟨⟨le_rfl, bot_le⟩, fun _ hz => hz.1⟩
  rename_i y
  refine ⟨⟨rossiSpectrum_coe_le.2 inter_subset_left, rossiSpectrum_coe_le.2 inter_subset_right⟩, ?_⟩
  rintro z ⟨hx, hy⟩
  cases z using WithBot.recBotCoe
  · exact (WithBot.coe_ne_bot (le_bot_iff.mp hx)).elim
  exact rossiSpectrum_coe_le.2
    (subset_inter (rossiSpectrum_coe_le.1 hx) (rossiSpectrum_coe_le.1 hy))

instance {n : ℕ} : SemilatticeSup (RossiSpectrum.Face n) :=
  SemilatticeSup.ofIsLUB rossiSpectrum_join rossiSpectrum_join_lub

/-- Rossi's rank is the dimension of a face, with rank −1 at bottom. -/
def RossiSpectrum.rank {n : ℕ} : RossiSpectrum.Face n → ℤ
  | none => -1
  | some x => (n : ℤ) - 1 - x.cuts.card

/-- An inclusion-minimal family of distinct atoms with join equal to the given face. -/
def RossiSpectrum.HasIrredundantFamily {α : Type*} [SemilatticeSup α] [OrderBot α]
    (x : α) (k : ℕ) : Prop :=
  ∃ A : Finset α, A.card = k ∧ (∀ a ∈ A, IsAtom a) ∧
    A.sup id = x ∧ ∀ B : Finset α, B ⊂ A → B.sup id < x

/-- Rossi, arXiv:2611.25741v1, §10.3 item 4, first question. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (x : RossiSpectrum.Face n), 2 ≤ RossiSpectrum.rank x → ∀ (k : ℕ),
    RossiSpectrum.HasIrredundantFamily x k ↔ 2 ≤ k ∧ (k : ℤ) ≤ RossiSpectrum.rank x
