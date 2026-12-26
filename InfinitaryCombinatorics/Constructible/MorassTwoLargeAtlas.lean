import InfinitaryCombinatorics.Constructible.MorassTwoPaths
import InfinitaryCombinatorics.Constructible.MorassTwoBothRows
import InfinitaryCombinatorics.Constructible.MorassTwoAtlasDiagram

/-! # The internal size test and native path chains

The set of paths and the comparison relation are read both ways.
Cardinal bounds refer to the internal set of codes throughout.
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
variable {C : Drawing E D H θ} {Q : M.Domain}

theorem ReadsPath.comparable {p q : C.native.Path} {m n w : M.Domain}
    (r : C.ReadsPath m p) (s : C.ReadsPath n q) (base : Base E.zf w (E.val H)) :
    p = q ∨ p.Below q ∨ q.Below p :=
  (or_congr (r.eq_iff s) (or_congr (r.below_iff s) (s.below_iff r))).mp
    (compare_paths base C.rows.stage.diag r.write s.write)

def ReadsPaths (C : Drawing E D H θ) (Q : M.Domain) (P : Set C.native.Path) : Prop :=
  (∀ m, M.mem m Q → ∃ p ∈ P, C.ReadsPath m p) ∧
    ∀ p ∈ P, ∃ m, M.mem m Q ∧ C.ReadsPath m p

theorem chain_iff (C : Drawing E D H θ) :
    Chain_d D (E.val H) Q ↔ ∃ P, C.ReadsPaths Q P ∧ C.native.PathChain P := by
  constructor
  · rintro ⟨⟨z,qz⟩,paths,cmp⟩
    let P := {p : C.native.Path | ∃ m, M.mem m Q ∧ C.ReadsPath m p}
    obtain ⟨t,rt⟩ := C.read_path (paths _ qz)
    refine ⟨P,⟨?_,fun _ h => h⟩,⟨t,z,qz,rt⟩,?_⟩
    · intro m u
      obtain ⟨p,r⟩ := C.read_path (paths _ u)
      exact ⟨p,⟨m,u,r⟩,r⟩
    rintro p ⟨m,a,r⟩ q ⟨n,b,s⟩
    exact (or_congr (r.eq_iff s) (or_congr (r.below_iff s) (s.below_iff r))).mp (cmp _ a _ b)
  rintro ⟨P,⟨get,put⟩,⟨p,pp⟩,cmp⟩
  obtain ⟨m,mq,_⟩ := put _ pp
  refine ⟨⟨m,mq⟩,?_,?_⟩
  · intro z a
    obtain ⟨_,_,r⟩ := get _ a
    exact r.write
  intro x a y b
  obtain ⟨_,u,r⟩ := get _ a
  obtain ⟨_,v,s⟩ := get _ b
  exact (or_congr (r.eq_iff s) (or_congr (r.below_iff s) (s.below_iff r))).mpr (cmp _ u _ v)

end Drawing

namespace Coordinates
variable (E : Coordinates M)
variable {J T : E.Axis.{u}} {U V Q w : M.Domain}

def NativeLargeAtlas (J T : E.Axis.{u}) (D U V Q : M.Domain) : Prop :=
  Diagram_d D (E.val J) ∧ Jensen.MorassTwo.Low_d (E.val J) D ∧
    Proper_d (pairs E.zf) D U V (E.val J) (E.val T) ∧
    (¬ M.CardinalLessOrEqual (pairs E.zf) Q (E.val T)) ∧
    ∃ C : Drawing E D T T, ∃ S : Stages C.native J.ToType,
      C.ReadsFamily U S.θ S.F ∧ S.HasSuffixes ∧
      (∃ P, C.ReadsPaths Q P ∧ C.native.PathChain P) ∧
      ∀ (i : J.ToType) (x y : T.ToType) (m : M.Domain),
        Piece_d D U V (E.val T) (E.point i) (E.point x) (E.point y) m ↔
          x < S.θ i ∧ Rd_entry_d (E.point i) m V ∧
            ∃ f : Embedding C.native x y, C.Reads m f

theorem large_atlas_iff (base : Base E.zf w (E.val J))
    (ht : M.IsHartogsNumber (pairs E.zf) (E.val T) (E.val J)) :
    LargeAtlas_d (pairs E.zf) (E.val J) (E.val T) D U V Q ↔
      E.NativeLargeAtlas J T D U V Q := by
  constructor
  · intro a
    obtain ⟨d,b⟩ := a.build base ht
    obtain ⟨kt,t⟩ := base.next ht
    have domain : RowDomain E D T T := by
      refine ⟨⟨t.ord,d⟩,?_⟩
      rintro i x ⟨_,_,c,m⟩
      exact t.ord.transitive _ (b _ (E.point_mem i) _ _ c) _ m
    obtain ⟨p,_,l⟩ := a.2.2.2
    have n : NarrowLevels_d U (E.val J) (E.val T) :=
      fun _ i _ _ c => t.ord.transitive _ kt _ (p.2.1 _ i _ _ c)
    obtain ⟨S,r⟩ := (domain.picture.stages_iff (J := J) n).mp p.1.1
    exact ⟨a.1,a.2.1,p,l,domain.picture,S,r,r.suffixes,
      domain.picture.chain_iff.mp (a.chain base ht),r.proper_piece_iff⟩
  rintro ⟨d,n,p,l,C,_,_,_,c,_⟩
  exact ⟨d,n,graph_rows C.rows.stage.diag,p,(C.chain_iff.mpr c).2.1,l⟩

end Coordinates

namespace Universe
variable {α β γ : Ordinal.{u}}

theorem large_atlas_in_L_iff (h : RegularInL α) (s : SuccessorInL α β)
    (t : SuccessorInL β γ) :
    (∃ D U V Q, inner.coordinates.NativeLargeAtlas (inner.axis α) (inner.axis β) D U V Q) ↔
      NativeMorassTwo inner α β γ := by
  have ht := (successor_iff _ _).mpr s
  have hu := (successor_iff _ _).mpr t
  rw [morass_two_iff h s t,← large_iff h.base ht hu]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    (inner.coordinates.large_atlas_iff (J := inner.axis α) (T := inner.axis β) h.base ht).symm

end Universe
end InfinitaryCombinatorics.Constructible
