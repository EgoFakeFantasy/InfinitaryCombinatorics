import Formalizations.CHBracket.Recursion

/-!
# A protection schedule for arbitrary countable targets

The rank of a stage is given by an injection of the target into ℕ.
Including the current support as well as earlier ones means that
failures after a coordinate has appeared form a finite set of stages.
This statement applies simultaneously to all intermediate limits.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket
open Set
open scoped Classical
noncomputable section

namespace Schedule

def rank (target i : OmegaOne) : ℕ := by
  have : Countable (Iio target) := (pred_countable target).to_subtype
  exact if h : i < target then (Countable.exists_injective_nat (Iio target)).choose ⟨i,h⟩ else 0

theorem rank_inj {target i j : OmegaOne} (hi : i < target) (hj : j < target)
    (he : rank target i = rank target j) : i = j := by
  have : Countable (Iio target) := (pred_countable target).to_subtype
  simp only [rank,dite_eq_left hi,dite_eq_left hj] at he
  exact congrArg Subtype.val ((Countable.exists_injective_nat (Iio target)).choose_spec he)

theorem finite_stages (target η : OmegaOne) (k : ℕ) :
    {i : Iio η | i.val < target ∧ rank target i.val ≤ k}.Finite := by
  have inj : Set.InjOn (fun i : Iio η => rank target i.val)
      {i : Iio η | i.val < target ∧ rank target i.val ≤ k} :=
    fun _ hi _ hj he => Subtype.ext (rank_inj hi.1 hj.1 he)
  exact Set.Finite.of_injOn (fun _ hi => hi.2) inj (finite_le_nat k)

def stages (target η : OmegaOne) : Finset (Iio η) :=
  (finite_stages target η (rank target η)).toFinset

theorem stages_mem {target η : OmegaOne} {i : Iio η} (hi : i.val < target)
    (h : rank target i.val ≤ rank target η) : i ∈ stages target η :=
  ((finite_stages target η _).mem_toFinset).mpr ⟨hi,h⟩

end Schedule

abbrev Guard (S : Type) := Finset S × ℕ

/-- `listing q n` is a finite, increasing exhaustion of the support of q.
The fusion hypothesis requires eventual preservation on each coordinate,
with no uniform bound over the whole support. -/
structure SupportFusion (Q S : Type) [Preorder Q] where
  listing : Q → ℕ → Finset S
  increases : ∀ q, Monotone (listing q)
  pure : Guard S → Q → Q → Prop
  sub : ∀ {g q r}, pure g q r → r ≤ q
  reduce : ∀ {g : Guard S} {q r}, pure g q r →
    ∀ v ∈ g.1, ∀ n ≤ g.2, pure ({v},n) q r
  fuse : ∀ (η : OmegaOne) (q : Q) (a b : Past η Q),
    (∀ i, Fused pure q (earlier a i) (earlier b i) (a i)) → (∀ i, b i ≤ a i) →
    (∀ i k, ∀ v ∈ listing (a i) k, ∀ n,
      {j : Iio η | i ≤ j ∧ ¬ pure ({v},n) (a j) (b j)}.Finite) →
    ∃ r, Fused pure q a b r

namespace SupportFusion
open Schedule
variable {Q S : Type} [Preorder Q] (F : SupportFusion Q S)

def protect (target η : OmegaOne) (hist : Past η Q) (q : Q) : Guard S :=
  let k := Schedule.rank target η
  (F.listing q k ∪ (stages target η).biUnion (fun i => F.listing (hist i) k), k)

theorem eventual_preservation {target η : OmegaOne} (le : η ≤ target)
    {a b : Past η Q} (h : ∀ j, F.pure
      (F.protect target j.val (earlier a j) (a j)) (a j) (b j))
    (i : Iio η) (k : ℕ) (v : S) (hv : v ∈ F.listing (a i) k) (n : ℕ) :
    {j : Iio η | i ≤ j ∧ ¬ F.pure ({v},n) (a j) (b j)}.Finite := by
  let M := max (Schedule.rank target i.val) (max k n)
  apply (finite_stages target η M).subset
  rintro j ⟨ij,out⟩
  refine ⟨(mem_Iio.mp j.property).trans_le le,le_of_not_gt fun lt => out ?_⟩
  have bound : max k n ≤ Schedule.rank target j.val := (le_max_right _ _).trans lt.le
  have hv' := F.increases (a i) ((le_max_left _ _).trans bound) hv
  apply F.reduce (h j) v _ n ((le_max_right _ _).trans bound)
  rcases ij.eq_or_lt with rfl|lt'
  · exact Finset.mem_union_left _ hv'
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨i.val,lt'⟩,?_,hv'⟩)
  exact stages_mem ((mem_Iio.mp i.property).trans_le le) ((le_max_left _ _).trans lt.le)

def rule : FusionRule Q (Guard S) where
  pure := F.pure
  sub := F.sub
  guard := F.protect
  close := by
    intro target η le q a b init h
    exact F.fuse η q a b init (fun i => F.sub (h i)) (F.eventual_preservation le h)

end SupportFusion
end
end InfinitaryCombinatorics.Formalizations.CHBracket
