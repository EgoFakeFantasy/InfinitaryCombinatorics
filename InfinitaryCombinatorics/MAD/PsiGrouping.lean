import InfinitaryCombinatorics.MAD.PsiZeroDimensional
import InfinitaryCombinatorics.MAD.Mrowka
import InfinitaryCombinatorics.MAD.StrongKatetov

/-!
# The finite grouping quotient of Ψ-spaces

Hrušák–García Ferreira, *Ordering MAD families a la Katětov*,
Lemma 5.7 and Theorem 5.10. All maps fix the isolated part. «Two-to-one»
means that the fibres have size at most two, not exactly two.
-/
namespace InfinitaryCombinatorics.MADTheory.Grouping
open Set TBE TBE.PsiSpace

/-- The fibres have cardinality at most two, including empty fibres. -/
def Binary {X Y : Type} (q : X → Y) : Prop :=
  ∀ y, ∀ x : X, q x = y → ∃ z, ∀ w, q w = y → w = x ∨ w = z

theorem Binary.finite {X Y : Type} {q : X → Y} (h : Binary q) (y : Y) :
    {a | q a = y}.Finite := by
  by_cases ne : ∃ a, q a = y
  · obtain ⟨a,ha⟩ := ne
    obtain ⟨b,hb⟩ := h y a ha
    exact ((finite_singleton b).insert a).subset fun w hw => hb w hw
  exact finite_empty.subset fun a ha => (ne ⟨a,ha⟩).elim

variable {A : Set (Set ℕ)} {Y : Type} (q : A → Y)

/-- The canonical map from an individual row to its block. -/
def parent (a : A) : family q := ⟨block q (q a),mem_image_of_mem _ (mem_range_self _)⟩

theorem parent_onto : Function.Surjective (parent q) := by
  rintro ⟨_,y,⟨a,rfl⟩,rfl⟩
  exact ⟨a,rfl⟩

/-- The natural map fixes each natural and collapses only rows of
the same colour. -/
def project : PsiSpace A → PsiSpace (family q)
  | nat n => nat n
  | point a => point (parent q a)

theorem project_onto : Function.Surjective (project q) := by
  rintro (n | b)
  · exact ⟨nat n,rfl⟩
  obtain ⟨a,rfl⟩ := parent_onto q b
  exact ⟨point a,rfl⟩

theorem project_continuous : Continuous (project q) := by
  refine continuous_def.mpr fun U hU => isOpen_iff.mpr ?_
  intro a ha
  exact (isOpen_iff.mp hU (parent q a) ha).subset fun n hn =>
    ⟨row_subset q a hn.1,hn.2⟩

variable (fin : ∀ y, {a | q a = y}.Finite)
include fin

theorem project_closed : IsClosedMap (project q) := by
  intro K hk
  apply isOpen_compl_iff.mp
  refine isOpen_iff.mpr ?_
  rintro ⟨_,y,hy,rfl⟩ ny
  have part (a : A) (e : q a = y) : (a.val \ nat ⁻¹' Kᶜ).Finite := by
    refine isOpen_iff.mp hk.isOpen_compl a (fun m => ny ⟨point a,m,?_⟩)
    exact congrArg point (Subtype.ext (congrArg (block q) e))
  refine ((fin y).biUnion (t := fun a : A => a.val \ nat ⁻¹' Kᶜ) part).subset ?_
  intro n hn
  obtain ⟨a,ha,h⟩ := mem_iUnion₂.mp (show n ∈ block q y from hn.1)
  have inK : nat n ∈ project q '' K := Classical.byContradiction fun j => hn.2 j
  obtain ⟨z,hz,he⟩ := inK
  refine mem_iUnion₂.mpr ⟨a,ha,h,?_⟩
  cases z with
  | nat m =>
    have eq : m = n := nat.inj he
    subst m
    exact fun nh => nh hz
  | point => cases he

theorem project_binary (ha : ADFamily A) (h : Binary q) :
    Binary (project q) := by
  rintro _ (n|a) rfl
  · refine ⟨nat n,?_⟩
    rintro (m|b) e
    · exact Or.inl (congrArg nat (nat.inj e))
    · cases e
  obtain ⟨b,hb⟩ := h (q a) a rfl
  refine ⟨point b,?_⟩
  rintro (m|w) e
  · cases e
  have eq : parent q w = parent q a := point.inj e
  have u : q w = q a := injOn q fin ha (mem_range_self _) (mem_range_self _)
    (congrArg Subtype.val eq)
  exact (hb w u).imp (congrArg point) (congrArg point)

/-- Grouping finitely many rows does not change their generated ideal. -/
theorem identical_ideal (s : Set ℕ) : InIdeal (family q) s ↔ InIdeal A s := by
  have move {B D : Set (Set ℕ)} (i : InIdeal B s)
      (k : ∀ b ∈ B, InIdeal D b) : InIdeal D s := by
    simpa only [image_id] using i.image (f := id) (B := D)
      (fun b hb => by simpa only [image_id] using k b hb)
  constructor
  · intro i
    refine move i ?_
    rintro _ ⟨y,_,rfl⟩
    refine ⟨Subtype.val '' {a | q a = y},(fin y).image _,?_,finite_empty.subset ?_⟩
    · rintro _ ⟨a,_,rfl⟩
      exact a.property
    rintro n ⟨hn,nn⟩
    obtain ⟨a,h,m⟩ := mem_iUnion₂.mp hn
    exact (nn (mem_iUnion₂.mpr ⟨a.val,mem_image_of_mem _ h,m⟩)).elim
  intro i
  exact move i fun a ha => (inIdeal_of_mem (parent q ⟨a,ha⟩).property).mono (row_subset q ⟨a,ha⟩)

end InfinitaryCombinatorics.MADTheory.Grouping
