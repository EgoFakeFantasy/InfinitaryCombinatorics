import InfinitaryCombinatorics.Constructible.InnerGraph
import Mathlib.SetTheory.Ordinal.Family

/-! # Every ordinal of the two concrete models has a native index

Use well-foundedness of the small graph model only for this external
comparison. The internal square proof works independently of it. -/

noncomputable section
namespace InfinitaryCombinatorics.Constructible

open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen
open InfinitaryCombinatorics.Jensen.Square

universe u v

open YesMetaZFC.Model.SmallGraph

namespace Universe
variable {θ α β : Ordinal.{u}} {κ : Cardinal.{u}}

theorem all_ordinals {x : V.{u}.Domain} (o : V.IsOrdinal x) :
    ∃ α : Ordinal.{u}, x = ordinals.val α := by
  induction x using SG_set.mem_wf.induction with
  | h x ih =>
    obtain ⟨ι,f,r⟩ := SG_set.small_presentation x
    have m (i) : V.mem (f i) x := (r _).mpr ⟨i,rfl⟩
    choose a ha using fun i => ih (f i) (m i) (o.mem (m i))
    refine ⟨⨆ i, a i + 1,?_⟩
    apply zf.1.eq_of_same_members
    intro y
    constructor
    · intro n
      obtain ⟨i,rfl⟩ := (r _).mp n
      exact (ordinals.members _ _).mpr ⟨_,lt_iSup_add_one a i,ha i⟩
    intro n
    obtain ⟨β,l,rfl⟩ := (ordinals.members _ _).mp n
    obtain ⟨i,k⟩ := lt_iSup_add_one_iff.mp l
    have t : V.mem (ordinals.val (a i)) x := ha i ▸ m i
    rcases k.eq_or_lt with e|e
    · exact e.symm ▸ t
    exact o.transitive _ t _ (ordinals.into e)

theorem inner_ordinals {x : L.{u}.Domain} (o : L.IsOrdinal x) :
    ∃ α : Ordinal.{u}, x = inner.val α := by
  obtain ⟨α,e⟩ := all_ordinals ((l_ordinal_iff_l (ZF.models_kpi_l zf) x).mp o)
  exact ⟨α,Subtype.ext e⟩

theorem inner_holds_iff (α θ : Ordinal.{u}) :
    Holds (inner.val α) (inner.val θ) ↔
      ∃ C : θ.ToType → Set θ.ToType, L_d (M := V) (sequence C) ∧ ShortClubs α C := by
  rw [inner.holds_iff]
  exact exists_congr fun C => and_congr (represented_iff C) Iff.rfl

end Universe

end InfinitaryCombinatorics.Constructible
