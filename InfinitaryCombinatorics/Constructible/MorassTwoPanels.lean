import InfinitaryCombinatorics.Constructible.MorassTwoColumns
import MorassTwoPanelLaw
import InfinitaryCombinatorics.Constructible.InnerCardinals

/-! # Reading an induced lower diagram and all three lifted actions

One new drawing supplies the induced arrows, the unchanged proper
upper stages and every truncation of an ordinary terminal map.
The old drawing reads the representatives in each point row.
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


variable {J B P : E.Axis.{u}} {U V R F A L₀ : M.Domain}

namespace Drawing

def ReadsPanels (T : Drawing E F B P) (D U V : M.Domain) (J : E.Axis.{u}) (R : M.Domain) : Prop :=
  ∀ (x y : B.ToType) g, GeneratedLeg_d D U V (E.val J) R (E.point x) (E.point y) g ↔
    ∃ t : Arrow T.native, t.src = x ∧ t.dst = y ∧ g = T.code t

def ReadsTruncations (T : Drawing E F B P) (D U V : M.Domain) (J : E.Axis.{u})
    (R A : M.Domain) : Prop :=
  (∀ i m, Rd_entry_d i m A → ∃ f, Map_d V i (E.val J) f ∧
    PanelOver_d D U V (E.val J) R F i f m) ∧
  ∀ i f, Map_d V i (E.val J) f → ∃ m, Rd_entry_d i m A ∧
    PanelOver_d D U V (E.val J) R F i f m ∧
    ∀ a x : B.ToType, Rd_entry_d (E.point a) (E.point x) f →
      ∃ h : Embedding T.native a x, T.Reads m h

variable (T : Drawing E F B P)
variable (ctx : PanelLimit E.zf D (E.val H) U V (E.val J) L₀ (E.val B) R F)
include ctx T

theorem read_panels : T.ReadsPanels D U V J R := by
  intro x y g
  rw [← ctx.leg_iff (E.point_mem y)]
  refine ⟨T.decode_leg,?_⟩
  rintro ⟨t,rfl,rfl,rfl⟩
  exact T.leg_code t

theorem truncations_iff :
    T.ReadsTruncations D U V J R A ↔ PanelPieces_d D U V (E.val J) R F A := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro i f s
    obtain ⟨_,m,o,_⟩ := h.2 _ _ s
    exact ⟨_,m,o⟩
  intro h
  refine ⟨h.1,?_⟩
  intro i f s
  obtain ⟨m,t,o⟩ := h.2 _ _ s
  refine ⟨m,t,o,?_⟩
  intro a x r
  have cut : PanelCut E.zf D (E.val H) U V (E.val J) L₀ (E.val B) R F i f m
      (E.point a) (E.point x) := ⟨ctx,s,r,o⟩
  exact T.read_embedding cut.embedding

end Drawing

namespace Drawing

def Induced (C : Drawing E D H θ) (S : Stages C.native J.ToType)
    (B : E.Axis.{u}) (U V R F A : M.Domain) : Prop :=
  C.ReadsColumns S B U V R ∧ PanelTable_d D U V (E.val J) (E.val B) R F ∧
    ∃ P : E.Axis.{u}, ∃ T : Drawing E F B P, ∃ Q : Stages T.native J.ToType,
      T.ReadsFamily U Q.θ Q.F ∧ Q.HasSuffixes ∧ T.ReadsPanels D U V J R ∧
      T.ReadsTruncations D U V J R A ∧
      ∀ (i : J.ToType) (x y : B.ToType) m,
        Piece_d F U A (E.val B) (E.point i) (E.point x) (E.point y) m ↔
          x < Q.θ i ∧ Rd_entry_d (E.point i) m A ∧
            ∃ f : Embedding T.native x y, T.Reads m f

variable {C : Drawing E D H θ} {S : Stages C.native J.ToType}

theorem ReadsFamily.induced_iff (r : C.ReadsFamily U S.θ S.F)
    (axes : ∀ a, M.IsOrdinal a → ∃ P : E.Axis.{u}, E.val P = a)
    (ctx : LimitProjection E.zf D (E.val H) U V (E.val J) L₀ (E.val B)) :
    InducedLimit_d D U V (E.val J) (E.val B) R F A ↔ C.Induced S B U V R F A := by
  constructor
  · rintro ⟨cols,t,p,d,a₀,_⟩
    have c : PanelLimit E.zf D (E.val H) U V (E.val J) L₀ (E.val B) R F := ⟨⟨ctx,cols⟩,t⟩
    have st : Stage E.zf F (E.val B) := ⟨ctx.target,d⟩
    obtain ⟨_,o,b⟩ := label_space st
    obtain ⟨P,rfl⟩ := axes _ o
    have dom : RowDomain E F B P := ⟨st,fun i => b _ (E.point_mem i)⟩
    have n : NarrowLevels_d U (E.val J) (E.val B) := by
      intro i ij w A ci
      obtain ⟨_,k,_,_,z,l⟩ := ctx.original_end ij ci
      exact ctx.lt k z l
    obtain ⟨Q,s⟩ := (dom.picture.stages_iff (J := J) n).mp a₀.1
    exact ⟨(r.columns_iff axes ctx).mp cols,t,P,dom.picture,Q,s,s.suffixes,
      dom.picture.read_panels c,(dom.picture.truncations_iff c).mpr p,s.proper_piece_iff⟩
  rintro ⟨a₀,t,_,T,_,_,_,_,codes,_⟩
  have cols := (r.columns_iff axes ctx).mpr a₀
  have c : PanelLimit E.zf D (E.val H) U V (E.val J) L₀ (E.val B) R F := ⟨⟨ctx,cols⟩,t⟩
  have p := (T.truncations_iff c).mp codes
  exact ⟨cols,t,p,T.rows.stage.diag,c.atlas p,fun _ yt _ _ => c.leg_iff yt,
    fun _ o _ _ => c.previous o⟩

end Drawing

namespace Universe
variable {α β γ δ : Ordinal.{u}} {D U V L₁ R F A : L.{u}.Domain}
variable {C : Drawing inner.coordinates D (inner.axis α) (inner.axis β)}
variable {S : Stages C.native γ.ToType}

theorem induced_in_L_iff (r : C.ReadsFamily (J := inner.axis γ) U S.θ S.F)
    (ctx : LimitProjection innerZF D (inner.val α) U V (inner.val γ) L₁ (inner.val δ)) :
    InducedLimit_d D U V (inner.val γ) (inner.val δ) R F A ↔
      C.Induced (J := inner.axis γ) S (inner.axis δ) U V R F A :=
  r.induced_iff (B := inner.axis δ) (fun _ o => by
    obtain ⟨ξ,rfl⟩ := inner_ordinals o
    exact ⟨inner.axis ξ,rfl⟩) ctx

theorem induced_in_L (r : C.ReadsFamily (J := inner.axis γ) U S.θ S.F)
    (ctx : LimitProjection innerZF D (inner.val α) U V (inner.val γ) L₁ (inner.val δ))
    (h : RegularInL γ) :
    ∃ R F A, C.Induced (J := inner.axis γ) S (inner.axis δ) U V R F A := by
  obtain ⟨_,_,_,p⟩ := ctx.induce_regular h.base
  exact ⟨_,_,_,(induced_in_L_iff r ctx).mp p⟩

end Universe
end InfinitaryCombinatorics.Constructible
