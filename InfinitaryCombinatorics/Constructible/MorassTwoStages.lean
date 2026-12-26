import InfinitaryCombinatorics.Constructible.MorassTwoAmalgamation
import InfinitaryCombinatorics.Constructible.MorassTwoUnions

/-! # The two-way translation of the complete upper table

We keep the same code and the same table of incoming embeddings.
The outer index includes the terminal stage.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.MorassTwo
open InfinitaryCombinatorics.MorassTwo

universe u v
variable {M : Structure.{v}} {D : M.Domain}
variable {E : Coordinates M} {H θ : E.Axis.{u}}
namespace Drawing
variable {C : Drawing E D H θ}
variable {J : E.Axis.{u}} {U : M.Domain}
variable {T : J.ToType → H.ToType}
variable {F : ∀ i j, Set (Embedding (C.native) (T i) (T j))}
variable {i j k : J.ToType} {m n r : M.Domain}

namespace ReadsFamily
variable (B : C.ReadsFamily U T F)
include B

theorem transition (s : Stages_d D U (E.val J)) (k : J.ToType) :
    Transition_d D U (E.point k) (E.point (T k)) := by
  obtain ⟨_,v⟩ := B.cell k
  exact s.row (E.point_mem k) v

theorem triple (s : Stages_d D U (E.val J)) (ij : i < j) (jk : j < k) :
    (∀ f ∈ F i j, ∀ g ∈ F j k, Embedding.thenMap f g ∈ F i k) ∧
      (∀ t ∈ F i k, ∃ f ∈ F i j, ∃ g ∈ F j k, t = Embedding.thenMap f g) := by
  obtain ⟨_,v⟩ := B.cell i
  exact (B.triple_iff ij jk).mp ((B.transition s k).triple (E.point_lt.mpr ij)
    (E.point_lt.mpr jk) v)

/-- At limit stages the same raw table supplies all three coverages
and simultaneous directedness. -/
def native (s : Stages_d D U (E.val J)) : Stages (C.native) J.ToType where
  θ := T
  F := F
  compose := fun ij jk hf hg => (B.triple s ij jk).1 _ hf _ hg
  factor := fun ij jk ht => (B.triple s ij jk).2 _ ht
  successor := by
    intro i j w
    obtain ⟨_,v⟩ := B.cell i
    exact (B.amalgamation_iff w.1).mp ((B.transition s j).step (E.last.mpr w) v)
  directed := by
    intro i k f g ik lim hf hg
    obtain ⟨_,c⟩ := B.cell i
    obtain ⟨_,x,R⟩ := B.put ik hf
    obtain ⟨_,y,Q⟩ := B.put ik hg
    have v := (B.transition s k).limit (E.point_limit ik lim)
    exact (B.join_iff R Q).mp (v.1 _ x.1 _ _ _ _ c x y)
  level_cover := fun {i k} ik lim => B.level_union_iff.mp
    ((B.transition s k).limit (E.point_limit ik lim)).2.1
  point_cover := fun {i k} ik lim => B.point_union_iff.mp
    ((B.transition s k).limit (E.point_limit ik lim)).2.2.1
  arrow_cover := fun {i k} ik lim => B.arrow_union_iff.mp
    ((B.transition s k).limit (E.point_limit ik lim)).2.2.2

omit B in
theorem write {S : Stages (C.native) J.ToType} (b : C.ReadsFamily U S.θ S.F) :
    Stages_d D U (E.val J) := by
  refine ⟨b.table,?_⟩
  intro w hw a A t
  obtain ⟨k,rfl⟩ := E.points hw
  obtain rfl := b.width t
  obtain ⟨x,hx⟩ := b.positive k
  refine ⟨(E.ordinal H).mem (E.point_mem _),⟨_,E.point_lt.mpr hx⟩,?_,?_,?_,?_⟩
  · intro u uk v D f p q
    obtain ⟨i,_,rfl⟩ := E.below uk
    obtain rfl := b.width p
    obtain ⟨_,_,R⟩ := b.get q
    exact R.embedding
  · intro u uk v vu y B p
    obtain ⟨j,jk,rfl⟩ := E.below uk
    obtain ⟨i,ij,rfl⟩ := E.below vu
    obtain rfl := b.width p
    exact (b.triple_iff ij jk).mpr
      ⟨fun _ hf _ hg => S.compose ij jk hf hg,fun _ ht => S.factor ij jk ht⟩
  · intro u uk v B p q
    obtain ⟨i,ik,rfl⟩ := E.below uk
    obtain rfl := b.width p
    exact (b.amalgamation_iff ik).mpr (S.successor (E.last.mp q))
  intro lim
  obtain ⟨_,w⟩ := lim.2.1
  obtain ⟨j,jk,_⟩ := E.below w
  have l := E.no_last lim
  refine ⟨?_,b.level_union_iff.mpr (S.level_cover jk l),
    b.point_union_iff.mpr (S.point_cover jk l),b.arrow_union_iff.mpr (S.arrow_cover jk l)⟩
  intro u uk v B f g p q r
  obtain ⟨i,ik,rfl⟩ := E.below uk
  obtain rfl := b.width p
  obtain ⟨_,hf,R⟩ := b.get q
  obtain ⟨_,hg,Q⟩ := b.get r
  exact (b.join_iff R Q).mpr (S.directed ik l hf hg)

end ReadsFamily

/-- Given an ordinal bound on the upper widths, the internal stages
and a single represented native diagram say the same thing. -/
theorem stages_iff (C : Drawing E D H θ)
    (bound : ∀ i, M.mem i (E.val J) → ∀ w A, Cell_d U i w A → M.mem w (E.val H)) :
    Stages_d D U (E.val J) ↔
      ∃ S : Stages (C.native) J.ToType, C.ReadsFamily U S.θ S.F := by
  constructor
  · intro s
    obtain ⟨_,_,B⟩ := C.read_family s bound
    exact ⟨B.native s,B⟩
  exact fun ⟨_,B⟩ => B.write

end Drawing

namespace Chart
variable {O : Ordinals.{u,v} M} {α β γ : Ordinal.{u}} {U : M.Domain}
variable (C : Chart O D α β) (h : C.Laws)

/-- The specialization to genuine ordinal charts. -/
abbrev Reads {a b : α.ToType} (m : M.Domain) (f : Embedding (C.native h) a b) : Prop :=
  (C.picture h).Reads m f

abbrev ReadsFamily {J : Ordinal.{u}} (U : M.Domain) (T : J.ToType → α.ToType)
    (F : ∀ i j, Set (Embedding (C.native h) (T i) (T j))) : Prop :=
  (C.picture h).ReadsFamily (J := O.axis J) U T F

theorem embedding_iff {a b : α.ToType} {m : M.Domain} :
    Embedding_d D (O.point a) (O.point b) m ↔
      ∃ f : Embedding (C.native h) a b, C.Reads h m f :=
  (C.picture h).embedding_iff (a := a) (b := b)

theorem stages_iff {J : Ordinal.{u}}
    (bound : ∀ i, M.mem i (O.val J) → ∀ w A, Cell_d U i w A → M.mem w (O.val α)) :
    Stages_d D U (O.val J) ↔
      ∃ S : Stages (C.native h) J.ToType, C.ReadsFamily h U S.θ S.F :=
  (C.picture h).stages_iff (J := O.axis J) bound

end Chart
end InfinitaryCombinatorics.Constructible
