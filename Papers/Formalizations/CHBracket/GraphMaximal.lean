import Formalizations.CHBracket.GraphFilter

/-!
# Recovering the ultrafilter and its nonprincipality

In the full graph universe the rows are indexed by all native subsets.
Thus an internal maximal filter determines an actual ultrafilter.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Native
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open Set Cardinal
open YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Constructible InfinitaryCombinatorics.Constructible.Universe
open InfinitaryCombinatorics.DoddJensen
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Forcing.Boolean (FirstUncountable_d NextCard_d)
open Object
namespace Measures
open Cubical Filter
open YesMetaZFC.SetTheory.LargeCardinal YesMetaZFC.SetTheory.FilterZF
variable {κ : Cardinal.{0}}

variable {U : V.{0}.Domain}

def recover (h : IsFilter_d (base κ) U) : Filter (Stage κ) where
  sets := {s | V.mem (subset s) U}
  univ_sets := by
    change V.mem (subset (Set.univ : Set (Stage κ))) U
    rw [all_points]
    exact h.2.1
  sets_of_superset a b := h.2.2.1 _ _ a (inclusion_iff.mpr b) (inOrdinal _)
  inter_sets := by
    intro s t a b
    change V.mem (subset s) U at a
    change V.mem (subset t) U at b
    obtain ⟨R,u,v,w⟩ := h.2.2.2 (subset s) (subset t) a b
    exact h.2.2.1 R (subset (s ∩ t)) u (by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := (mem_subset s x).mp (v x hx)
      exact (point_iff (s ∩ t) i).mpr ⟨hi,(point_iff t i).mp (w _ hx)⟩) (inOrdinal _)

def ultrafilter (h : Maximal_d (base κ) U) : Ultrafilter (Stage κ) :=
  Ultrafilter.ofComplNotMemIff (recover h.1) (by
    intro s
    change (¬ V.mem (subset sᶜ) U) ↔ V.mem (subset s) U
    constructor
    · intro no
      obtain ⟨P,p⟩ := ZF.exists_powerSet zf (base κ)
      exact (maximal_decides_d (ZF.modelsKP zf) p h (inOrdinal s) (compl s)).resolve_right no
    intro hs hn
    obtain ⟨r,u,v,w⟩ := h.1.2.2.2 _ _ hs hn
    obtain ⟨x,hx⟩ := h.2.1 _ u
    exact ((compl s x).mp (w _ hx)).2 (v _ hx))

theorem recover_code (h : Maximal_d (base κ) U) : code (ultrafilter h) = U :=
  family_read h.1.1

theorem nonprincipal (m : MeasureAt κ) : Ed_nonprincipal_d (code m.ultra) := by
  intro x A sing mem
  obtain ⟨s,hs,rfl⟩ := (mem_family _ _).mp mem
  have g : ∀ᶠ i in m.U, i ∈ s := hs
  obtain ⟨i,hi⟩ := g.exists
  obtain ⟨j,hj,ne⟩ := (g.and (m.free i)).exists
  exact ne (ordinals.point_inj (((sing _).mp ((point_iff s j).mpr hj)).trans
    ((sing _).mp ((point_iff s i).mpr hi)).symm))

theorem free {u : Ultrafilter (Stage κ)} (h : Ed_nonprincipal_d (code u)) (i : Stage κ) :
    ∀ᶠ j in u.toFilter, j ≠ i := by
  have no : ({i} : Set (Stage κ)) ∉ u := by
    intro m
    apply h (ordinals.point i) (subset {i}) _ ((code_iff _ _).mpr m)
    intro x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := (mem_subset _ x).mp hx
      exact congrArg _ (Set.mem_singleton_iff.mp hj)
    rintro rfl
    exact (point_iff _ _).mpr (Set.mem_singleton i)
  exact (u.mem_or_compl_mem _).resolve_left no

end Measures

end InfinitaryCombinatorics.Formalizations.CHBracket.Native
