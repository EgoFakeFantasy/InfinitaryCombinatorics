import Formalizations.CHBracket.ColorFiniteJoin
import Formalizations.CHBracket.ColorSplit

/-!
# The projected partition and its subjoins

The source value of any set of colours is exactly the regularized
union of the corresponding projected singleton values. This includes
the empty set and the entire palette.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}

namespace Hom
variable {P Q : System S J} {m : Marking P Q} (π : Hom m)
variable {U V W A X Y F G H d e r : S.Domain}
open Palette
variable {N E B : S.Domain}

def Piece (A x y a V) := ∃ U, Q.Tone A x y a U ∧ π.Maps U V
def Event (A x y E V) := ∃ U, Q.Band A x y E U ∧ π.Maps U V

theorem piece (A x y a : S.Domain) : ∃ V, π.Piece A x y a V := by
  obtain ⟨U,t⟩ := Q.tone A x y a
  obtain ⟨V,v⟩ := π.total (Q.tone_open t)
  exact ⟨V,U,t,v⟩

theorem event (A x y E : S.Domain) : ∃ V, π.Event A x y E V := by
  obtain ⟨U,t⟩ := Q.band A x y E
  obtain ⟨V,v⟩ := π.total (Q.band_open t)
  exact ⟨V,U,t,v⟩

theorem piece_unique (u : π.Piece A x y a V) (v : π.Piece A x y a W) : V = W := by
  obtain ⟨_,t,h⟩ := u
  obtain ⟨_,o,g⟩ := v
  exact π.unique h (Q.tone_unique o t ▸ g)

theorem event_unique (u : π.Event A x y E V) (v : π.Event A x y E W) : V = W := by
  obtain ⟨_,t,h⟩ := u
  obtain ⟨_,o,g⟩ := v
  exact π.unique h (Q.band_unique o t ▸ g)

theorem piece_open (u : π.Piece A x y a V) : P.Open V := π.range u.choose_spec.2
theorem event_open (u : π.Event A x y E V) : P.Open V := π.range u.choose_spec.2

theorem piece_event (u : π.Piece A x y a V) (v : π.Event A x y E W) (h : S.mem a E) :
    S.MemberSubset V W := by
  obtain ⟨_,t,l⟩ := u
  obtain ⟨_,o,g⟩ := v
  exact π.mono l g (Q.in_band t o h)

variable (t : Slice_d (S := S) d Q.B Q.R A x y)
include t

theorem piece_disjoint (i : S.mem a d) (j : S.mem b d)
    (u : π.Piece A x y a V) (v : π.Piece A x y b W)
    (l : S.mem p V) (k : S.mem p W) : a = b := by
  obtain ⟨_,r,h⟩ := u
  obtain ⟨_,s,g⟩ := v
  obtain ⟨_,c,z⟩ := π.compatible h g l k
  exact Q.same_tone t i j r s c z

theorem piece_test (i : S.mem a d) (s : S.MemberSubset E d)
    (u : π.Piece A x y a V) (v : π.Event A x y E W)
    (l : S.mem p V) (k : S.mem p W) : S.mem a E := by
  obtain ⟨_,r,h⟩ := u
  obtain ⟨_,b,g⟩ := v
  obtain ⟨_,c,z⟩ := π.compatible h g l k
  exact Q.outside t i s r b c z

theorem event_top : π.Event A x y d P.B := by
  obtain ⟨U,h⟩ := Q.band A x y d
  exact ⟨U,h,(Q.band_all t h).symm ▸ π.top⟩

variable (hw : S.IsOmega w) (fin : Finite_d (pairing P.z) w d)
include hw fin

theorem event_dense (s : S.MemberSubset E d) (u : π.Event A x y E W) (h : S.mem p W) :
    ∃ q, P.Has q ∧ P.Le q p ∧ ∃ a, S.mem a E ∧ ∃ V, π.Piece A x y a V ∧ S.mem q V := by
  obtain ⟨U,g,f⟩ := u
  obtain ⟨X,o,b⟩ := Q.tones_finite A x y hw (ZF.finite_subset_l (pairing P.z) P.zf fin s)
  obtain ⟨q,k,l,V,m',Y,v,z⟩ := π.finite_join hw o (fun W i =>
    Q.tone_open ((b W).mp i).choose_spec.2) f (by
      intro q r
      obtain ⟨p,k,l,a,h,W,w,i⟩ := Q.band_dense t s g r
      exact ⟨p,k,l,W,(b _).mpr ⟨a,h,w⟩,i⟩) h
  obtain ⟨a,i,r⟩ := (b _).mp m'
  exact ⟨q,k,l,a,i,Y,⟨V,r,v⟩,z⟩

theorem partition (h : P.Has p) :
    ∃ q, P.Has q ∧ P.Le q p ∧ ∃ a, S.mem a d ∧ ∃ V, π.Piece A x y a V ∧ S.mem q V :=
  π.event_dense t hw fin (fun _ u => u) (π.event_top t) h

theorem subjoin (s : S.MemberSubset E d) (u : π.Event A x y E W) :
    S.mem p W ↔ P.Has p ∧ ∀ q, P.Has q → P.Le q p →
      ∃ r, P.Has r ∧ P.Le r q ∧ ∃ a, S.mem a E ∧ ∃ V, π.Piece A x y a V ∧ S.mem r V := by
  have o := π.event_open u
  refine ⟨fun h => ⟨o.1 _ h,fun q k e => π.event_dense t hw fin s u (o.2.1 _ h _ k e)⟩,?_⟩
  rintro ⟨k,j⟩
  apply o.2.2 _ k
  intro q m' l
  obtain ⟨r,b,y,a,i,V,f,g⟩ := j q m' l
  exact ⟨r,b,y,π.piece_event f u i _ g⟩

end Hom
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
