import Formalizations.CHBracket.FusionPlan

/-!
# Continuous fusion across every countable ordinal

Each step has a precondition and a postcondition. At any earlier
limit the precondition already retains every uninterrupted protected
part of the history. This is precisely what permits inheritance at a
later limit of arbitrary countable cofinality.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

namespace Plan

variable (p : Full D)

def number : p.supp → ℕ := by
  have : Countable p.supp := p.small.to_subtype
  exact (Countable.exists_injective_nat p.supp).choose

theorem number_inj : Function.Injective p.number := by
  have : Countable p.supp := p.small.to_subtype
  exact (Countable.exists_injective_nat p.supp).choose_spec

theorem finite_list (m : ℕ) : {i : p.supp | p.number i ≤ m}.Finite :=
  Set.Finite.of_injOn (f := p.number) (fun _ h => h) (number_inj p).injOn (finite_le_nat m)

def listing (m : ℕ) := (p.finite_list m).toFinset.image Subtype.val

theorem in_list {m : ℕ} {v : Λ} :
    v ∈ p.listing m ↔ ∃ h : v ∈ p.supp, p.number ⟨v,h⟩ ≤ m := by
  simp [listing]

theorem lists : Monotone p.listing := by
  intro i j l v h
  obtain ⟨a,ha⟩ := p.in_list.mp h
  exact p.in_list.mpr ⟨a,ha.trans l⟩

theorem listed {v : Λ} (e : v ∈ p.supp) : ∃ k, v ∈ p.listing k :=
  ⟨_,p.in_list.mpr ⟨e,le_rfl⟩⟩

variable {η : OmegaOne} {q : Full D} {a b : Past η (Full D)}

theorem inherit (prior : ∀ i, Fused Pure q (earlier a i) (earlier b i) (a i))
    (i : Iio η) (g : Guard Λ) (e : ∀ j ≥ i, Pure g (a j) (b j)) :
    ∀ j ≥ i, Pure g (a i) (b j) := by
  intro j l
  rcases l.eq_or_lt with rfl|lt
  · exact e _ le_rfl
  have k : Pure g (a i) (a j) :=
    (prior j).keep ⟨i.val,lt⟩ g fun x h => e ⟨x.val,lt_trans (mem_Iio.mp x.property) j.property⟩ h
  exact k.trans (e _ lt.le)

theorem chain (prior : ∀ i, Fused Pure q (earlier a i) (earlier b i) (a i))
    (sub : ∀ i, b i ≤ a i) : Antitone b := by
  intro i j l
  rcases l.eq_or_lt with rfl|lt
  · exact le_rfl
  exact (sub j).trans ((prior j).chain ⟨i.val,lt⟩)

theorem uninterrupted [Nonempty (Iio η)]
    (prior : ∀ i, Fused Pure q (earlier a i) (earlier b i) (a i))
    (_sub : ∀ i, b i ≤ a i)
    (ok : ∀ i k, ∀ v ∈ (a i).listing k, ∀ n,
      {j : Iio η | i ≤ j ∧ ¬ Pure ({v},n) (a j) (b j)}.Finite)
    (v : Λ) (n : ℕ) :
    ∃ r, ∀ᶠ j in atTop, Pure ({v},n) r (b j) := by
  by_cases last : ∃ m : Iio η, ∀ i, i ≤ m
  · obtain ⟨m,hm⟩ := last
    exact ⟨b m,(eventually_ge_atTop m).mono fun i l =>
      by rw [le_antisymm (hm i) l]; exact Pure.refl _ _⟩
  push Not at last
  by_cases some : ∃ i, v ∈ (a i).supp
  · obtain ⟨i,hi⟩ := some
    obtain ⟨k,hk⟩ := (a i).listed hi
    obtain ⟨m,hm⟩ := (ok i k v hk n).exists_le
    obtain ⟨z,hz⟩ := last (max m i)
    have e : ∀ j ≥ z, Pure ({v},n) (a j) (b j) := by
      intro j l
      have gt := hz.trans_le l
      exact by_contra fun bad => ((le_max_left _ _).trans_lt gt).not_ge
        (hm j ⟨(le_max_right _ _).trans gt.le,bad⟩)
    exact ⟨a z,eventually_atTop.mpr ⟨z,inherit prior z _ e⟩⟩
  push Not at some
  refine ⟨⊤,Eventually.of_forall fun i => ⟨le_top,fun x k hk => ?_⟩⟩
  obtain ⟨j,l⟩ := last i
  have no : v ∉ (b i).supp := fun h => some j (Extends.supp ((prior j).chain ⟨i.val,l⟩) h)
  have eq : k = v := Finset.mem_singleton.mp hk
  subst k
  rw [pull_fixed _ no]

variable [WellFoundedLT Λ]

theorem fuse (η : OmegaOne) (q : Full D) (a b : Past η (Full D))
    (prior : ∀ i, Fused Pure q (earlier a i) (earlier b i) (a i))
    (sub : ∀ i, b i ≤ a i)
    (ok : ∀ i k, ∀ v ∈ (a i).listing k, ∀ n,
      {j : Iio η | i ≤ j ∧ ¬ Pure ({v},n) (a j) (b j)}.Finite) :
    ∃ r, Fused Pure q a b r := by
  rcases isEmpty_or_nonempty (Iio η) with none|some
  · exact ⟨q,le_rfl,fun i => isEmptyElim i,fun i => isEmptyElim i⟩
  have : Countable (Iio η) := (pred_countable η).to_subtype
  let E : Sequence (Iio η) D := ⟨b,chain prior sub,uninterrupted prior sub ok⟩
  let i := Classical.choice some
  exact ⟨E.fusion,(E.fusion_le i).trans ((sub i).trans (prior i).init),
    E.fusion_le,fun j g h => E.retain (eventually_atTop.mpr ⟨j,inherit prior j g h⟩)⟩

def fusionRule (D : Λ → Type) [∀ i, Inhabited (D i)] : SupportFusion (Full D) Λ where
  listing := listing
  increases := lists
  pure := Pure
  sub := Pure.sub
  reduce h _ e _ l := h.reduce (Finset.singleton_subset_iff.mpr e) l
  fuse := fuse

end Plan

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
