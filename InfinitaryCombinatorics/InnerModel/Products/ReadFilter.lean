import InfinitaryCombinatorics.InnerModel.Products.FilterScale
import InfinitaryCombinatorics.InnerModel.PresentedSets
import InfinitaryCombinatorics.Filters.Basic

/-! # Internal filters, mathlib filters and PCF ideals

In the full graph universe every internal subset is the code of a
subset of the small index type, and conversely. We can therefore use
the existing duality with mathlib filters for the two translations.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Products
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u
open PcfProject
open FilterZF
variable {X : Type u} {A U : V.{u}.Domain} (e : Presents X A)

theorem subset_iff {S T : Set X} :
    V.MemberSubset (e.ofSet S) (e.ofSet T) ↔ S ⊆ T := by
  constructor
  · intro sub i hi
    exact (e.belongs T i).mp (sub _ ((e.belongs S i).mpr hi))
  intro sub z m
  obtain ⟨i, hi, rfl⟩ := (e.inSet S z).mp m
  exact (e.belongs T i).mpr (sub hi)

theorem univ_eq : e.ofSet univ = A := by
  apply zf.1.eq_of_same_members
  intro z
  simp only [e.inSet, e.mem, mem_univ, true_and]

def readFilter (fil : IsFilter_d (ℳ := V) A U) : Filter X where
  sets := {S | V.mem (e.ofSet S) U}
  univ_sets := by
    change V.mem (e.ofSet univ) U
    rw [univ_eq e]
    exact fil.2.1
  sets_of_superset := fun {_ _} m sub =>
    fil.2.2.1 _ _ m ((subset_iff e).mpr sub) (e.contained _)
  inter_sets := by
    intro S T ms mt
    change V.mem (e.ofSet S) U at ms
    change V.mem (e.ofSet T) U at mt
    change V.mem (e.ofSet (S ∩ T)) U
    obtain ⟨B, bu, bs, bt⟩ := fil.2.2.2 (e.ofSet S) (e.ofSet T) ms mt
    obtain ⟨P, rfl⟩ := e.readSet (fil.1 B bu)
    exact fil.2.2.1 _ _ bu ((subset_iff e).mpr
      (subset_inter ((subset_iff e).mp bs) ((subset_iff e).mp bt))) (e.contained _)

def filterCode (D : Filter X) : V.{u}.Domain :=
  collect fun s : {S : Set X | S ∈ D} => e.ofSet s.val

theorem inFilter (D : Filter X) (B : V.{u}.Domain) :
    V.mem B (filterCode e D) ↔ ∃ S ∈ D, B = e.ofSet S := by
  refine (mem_collect (fun s : {S : Set X | S ∈ D} => e.ofSet s.val) B).trans ?_
  exact ⟨fun ⟨s, h⟩ => ⟨s.val, s.property, h⟩, fun ⟨S, m, h⟩ => ⟨⟨S, m⟩, h⟩⟩

theorem filterOfCode (D : Filter X) :
    IsFilter_d (ℳ := V) A (filterCode e D) := by
  refine ⟨?_, (inFilter e D A).mpr ⟨univ, Filter.univ_mem, (univ_eq e).symm⟩, ?_, ?_⟩
  · intro B h
    obtain ⟨S, _, rfl⟩ := (inFilter e D B).mp h
    exact e.contained S
  · intro B H h sub inside
    obtain ⟨S, sm, rfl⟩ := (inFilter e D B).mp h
    obtain ⟨T, rfl⟩ := e.readSet inside
    exact (inFilter e D _).mpr ⟨T, Filter.mem_of_superset sm ((subset_iff e).mp sub), rfl⟩
  intro B H hb hh
  obtain ⟨S, sm, rfl⟩ := (inFilter e D B).mp hb
  obtain ⟨T, tm, rfl⟩ := (inFilter e D H).mp hh
  exact ⟨_, (inFilter e D _).mpr ⟨S ∩ T, Filter.inter_mem sm tm, rfl⟩,
    (subset_iff e).mpr inter_subset_left, (subset_iff e).mpr inter_subset_right⟩

theorem read_code (D : Filter X) :
    readFilter e (filterOfCode e D) = D := by
  apply Filter.ext
  intro S
  change V.mem (e.ofSet S) (filterCode e D) ↔ S ∈ D
  rw [inFilter]
  refine ⟨?_, fun m => ⟨S, m, rfl⟩⟩
  rintro ⟨T, tm, eq⟩
  exact Filter.mem_of_superset tm ((subset_iff e).mp (eq ▸ fun _ m => m))

theorem code_read (fil : IsFilter_d (ℳ := V) A U) :
    filterCode e (readFilter e fil) = U := by
  apply zf.1.eq_of_same_members
  intro B
  rw [inFilter]
  constructor
  · rintro ⟨S, m, rfl⟩
    exact m
  intro bu
  obtain ⟨S, rfl⟩ := e.readSet (fil.1 B bu)
  exact ⟨S, bu, rfl⟩

theorem code_proper_iff (D : Filter X) :
    Proper_d (ℳ := V) (filterCode e D) ↔ D.NeBot := by
  constructor
  · intro proper
    rw [Filter.neBot_iff, ne_eq, ← Filter.empty_mem_iff_bot]
    intro bot
    obtain ⟨x, m⟩ := proper _ ((inFilter e D _).mpr ⟨∅, bot, rfl⟩)
    obtain ⟨_, bad, _⟩ := (e.inSet ∅ x).mp m
    exact bad
  intro h B bu
  obtain ⟨S, m, rfl⟩ := (inFilter e D B).mp bu
  obtain ⟨i, hi⟩ := Filter.nonempty_of_mem m
  exact ⟨_, (e.belongs S i).mpr hi⟩

theorem idealOfCode (fil : IsFilter_d (ℳ := V) A U) (proper : Proper_d U) :
    ∃ J : SetIdeal X, J.IsProper ∧ U = filterCode e (SetIdeal.dual J) := by
  refine ⟨SetIdeal.ofFilter (readFilter e fil), ?_, ?_⟩
  · rw [← SetIdeal.dual_neBot_iff, SetIdeal.dual_ofFilter,
      ← code_proper_iff e, code_read e fil]
    exact proper
  rw [SetIdeal.dual_ofFilter, code_read e fil]

end InfinitaryCombinatorics.DoddJensen.Products
