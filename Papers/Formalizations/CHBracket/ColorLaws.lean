import Formalizations.CHBracket.ColorTable
import Formalizations.CHBracket.OrdinalPresentation

/-!
# Bounded laws of a table of decisions

The poset can identify equivalent conditions. Lower closure makes
the reading independent of representatives. The laws use only bounded
quantifiers over conditions, vertices and colours.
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

namespace Palette
open Object
variable {κ d B R L F D V b p q r f x y a n i j : S.Domain}
local notation "under" => YesMetaZFC.Model.Forcing.Internal.Below_d S D V D
variable {A G : S.Domain}

set_predicate Slice_d / slice_m (d B R A x y) in S :=
  ⟪(∀ a ∈ d, ∀ q ∈ B, cell_sat_l(A,x,y,a,q) → ∀ r ∈ B, rd_entry0_sat_l(r,q,R) →
      cell_sat_l(A,x,y,a,r)) ∧
    (∀ q ∈ B, ∀ a ∈ d, ∀ n ∈ d, cell_sat_l(A,x,y,a,q) → cell_sat_l(A,x,y,n,q) →
      Formula.satisfies_extensionalEq_iff_eq(a,n)) ∧
    ∀ q ∈ B, ∃ r ∈ B, rd_entry0_sat_l(r,q,R) ∧ ∃ a ∈ d, cell_sat_l(A,x,y,a,r)⟫

set_predicate Valid_d / valid_m (κ d B R A) in S :=
  ⟪∀ x ∈ κ, ∀ y ∈ κ, Slice_d(d,B,R,A,x,y) ∧
    ∀ a ∈ d, ∀ q ∈ B, cell_sat_l(A,x,y,a,q) → cell_sat_l(A,y,x,a,q)⟫

theorem slice_delta {m} (d B R A x y : Term m) : (slice_m d B R A x y).IsDelta0 :=
  .conj (.forallMem _ <| .forallMem _ <| .imp (cell_delta ..) <| .forallMem _ <|
    .imp (rd_entry0_delta_l ..) (cell_delta ..)) <|
    .conj (.forallMem _ <| .forallMem _ <| .forallMem _ <|
      .imp (cell_delta ..) <| .imp (cell_delta ..) (.atom ..)) <|
    .forallMem _ <| .existsMem _ <|
      .conj (rd_entry0_delta_l ..) (.existsMem _ (cell_delta ..))

theorem valid_delta {m} (κ d B R A : Term m) : (valid_m κ d B R A).IsDelta0 :=
  .forallMem _ <| .forallMem _ <| .conj (slice_delta ..) <|
    .forallMem _ <| .forallMem _ <| .imp (cell_delta ..) (cell_delta ..)

variable {z : S.Models ZFC}
    (C : Presentation (pairing z) κ D V G B R L F)
    (H : Default (S := S) κ d D V b f p n)
    (E : Code (S := S) κ d B D V b f p n F A)
include C H E

theorem read (i : S.mem x κ) (j : S.mem y κ) (k : S.mem a d) (t : Entry_d S r q F) :
    Cell_d (S := S) A x y a q ↔ Shows_d (S := S) D V b f p n r x y a := by
  rw [E i j k (C.bounds t).2]
  refine ⟨?_,fun s => ⟨r,t,s⟩⟩
  rintro ⟨w,u,l⟩
  exact H.lower (C.bounds u).1 (C.bounds t).1 ((C.same t u).mp rfl).1 l

theorem valid : Valid_d (S := S) κ d B R A := by
  intro x i y j
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro a k q m t r w l
    obtain ⟨u,h,g⟩ := C.onto _ m
    obtain ⟨v,b,c⟩ := C.onto _ w
    exact (read C H E i j k c).mpr
      (H.lower h b ((C.read_order H.O c g).mp l) ((read C H E i j k g).mp t))
  · intro q m a k n l t u
    obtain ⟨_,_,v⟩ := C.onto _ m
    exact H.unique i j k l ((read C H E i j k v).mp t) ((read C H E i j l v).mp u)
  · intro q m
    obtain ⟨v,l,t⟩ := C.onto _ m
    obtain ⟨u,w,o,a,k,e⟩ := H.dense i j l
    obtain ⟨r,b,s⟩ := C.fn.2.2 _ w
    exact ⟨r,b,(C.read_order H.O s t).mpr o,a,k,(read C H E i j k s).mpr e⟩
  intro a k q m t
  obtain ⟨_,_,v⟩ := C.onto _ m
  exact (read C H E j i k v).mpr (Default.flip ((read C H E i j k v).mp t))

end Palette
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
