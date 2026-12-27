import Formalizations.CHBracket.ColorImage

/-!
# A partition coded by a single set in the ambient model

The graph indexes the projected Boolean values by the original
palette. Its subjoins can be computed from the graph and the
source order alone.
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
open Palette
variable {J i j p q a b c x y : S.Domain}

set_predicate SumAt_d / sumAt_m (B R F E p) in S :=
  ⟪∀ q ∈ B, rd_entry0_sat_l(q,p,R) → ∃ r ∈ B, rd_entry0_sat_l(r,q,R) ∧
    ∃ a ∈ E, ∃ V, rd_entry0_sat_l(a,V,F) ∧ r ∈ V⟫

namespace System
variable (P : System S J) {d F E V : S.Domain}

structure Partition (P : System S J) (d F : S.Domain) : Prop where
  total : ∀ a, S.mem a d → ∃ V, Rd_entry_d a V F
  unique : ∀ a V W, Rd_entry_d a V F → Rd_entry_d a W F → V = W
  values : ∀ a V, Rd_entry_d a V F → S.mem a d ∧ P.Open V
  disjoint : ∀ a b V W p, Rd_entry_d a V F → Rd_entry_d b W F → S.mem p V → S.mem p W → a = b
  dense : ∀ p, P.Has p → ∃ q, P.Has q ∧ P.Le q p ∧ ∃ a V, Rd_entry_d a V F ∧ S.mem q V

abbrev Sum (F E V) := ∀ p, S.mem p V ↔ P.Has p ∧ SumAt_d (S := S) P.B P.R F E p

theorem sum_unique {W} (u : P.Sum F E V) (v : P.Sum F E W) : V = W :=
  P.z.1.eq_of_same_members _ _ fun p => (u p).trans (v p).symm

end System

namespace Hom
variable {P Q : System S J} {m : Marking P Q} (π : Hom m)
variable {d A F V W E : S.Domain}

def Colours (d A x y F : S.Domain) : Prop :=
  Fn0_d d π.ran F ∧ ∀ a V, Rd_entry_d a V F ↔ S.mem a d ∧ π.Piece A x y a V

theorem colours (d A x y : S.Domain) : ∃ F, π.Colours d A x y F := by
  let I := kp_pair_l P.kp
  let B := Q.B
  let R := Q.R
  let G := π.graph
  let K := π.ran
  have Z := P.zf
  obtainₛ F, fn, h := ⟪a ∈ d ↦ V ∈ K | ∃ U,
    tone_sat_l(B,R,A,x,y,a,U) ∧ rd_entry0_sat_l(U,V,G)⟫ using I
  case total => exact fun a _ => π.piece A x y a
  case unique => exact fun _ _ _ _ => π.piece_unique
  case bound =>
    rintro _ _ _ ⟨_,_,k⟩
    exact (π.fn.bound_l k).2
  exact ⟨F,fn0_of_function_l P.kp fn,h⟩

variable (t : Slice_d (S := S) d Q.B Q.R A x y)
    (hw : S.IsOmega w) (fin : Finite_d (pairing P.z) w d) (f : π.Colours d A x y F)
include t hw fin f

theorem partition_graph : P.Partition d F := by
  refine ⟨fun _ h => ?_,fun _ _ _ u v => (fn0_function_l P.kp f.1).1.2 _ _ _ u v,
    fun _ _ u => ⟨(f.1.bound_l u).1,(π.output _).mp (f.1.bound_l u).2⟩,?_,?_⟩
  · obtain ⟨V,_,v⟩ := f.1.2.1 _ h
    exact ⟨V,v⟩
  · intro a b V W p u v
    obtain ⟨i,l⟩ := (f.2 _ _).mp u
    obtain ⟨j,k⟩ := (f.2 _ _).mp v
    exact π.piece_disjoint t i j l k
  intro p k
  obtain ⟨q,l,e,a,h,V,u,v⟩ := π.partition t hw fin k
  exact ⟨q,l,e,a,V,(f.2 _ _).mpr ⟨h,u⟩,v⟩

theorem sum (s : S.MemberSubset E d) (u : π.Event A x y E V) : P.Sum F E V := by
  intro p
  rw [π.subjoin t hw fin s u]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro h q k l
    obtain ⟨r,b,e,a,i,W,c,g⟩ := h q k l
    exact ⟨r,b,e,a,i,W,(f.2 _ _).mpr ⟨s a i,c⟩,g⟩
  intro h q k l
  obtain ⟨r,b,e,a,i,W,c,g⟩ := h q k l
  exact ⟨r,b,e,a,i,W,((f.2 _ _).mp c).2,g⟩

end Hom
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
