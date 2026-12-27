import Formalizations.CHBracket.HullLimit

/-!
# The hereditary sets at the successor of κ

The carrier for the closure argument is the power set of H(κ⁺).
It includes all its hereditary points and all relations on those points
coded by Kuratowski pairs.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Measurables
open YesMetaZFC.SetTheory.LargeCardinal
open InfinitaryCombinatorics.CountableSupport (pairing)
open Alternating Alternating.Pool
variable {S : Structure.{1}} {κ U D J w A B R F E H T K G Q N X Y V W P C O
  a b c d e f g h i j k m n p q r s t u v x y z η μ χ δ ν α β γ : S.Domain}

section
variable (M : Scale (S := S) κ)
local notation "I" => pairing M.zfc
local notation "size" => S.CardinalLessOrEqual I
local notation "short" => SmallSet_d I κ

structure Layer where
  H : S.Domain
  X : S.Domain
  power : S.IsPowerSetOf X H
  tr : S.TransitiveSet H
  contains : S.mem κ H
  bound : ∀ A, S.mem A H → size A κ
  close : ∀ A, S.MemberSubset A H → size A κ → S.mem A H

include M in
theorem layer : Nonempty (Layer M) := by
  obtain ⟨χ,h⟩ := ZF.exists_hartogsNumber M.zf I κ
  have reg := ZFC.hartogs_regular_l I M.zfc M.hw M.inf h
  have k := (h.2 κ M.ord).mpr (M.refl κ)
  obtain ⟨H,d⟩ := ZF.h_exists_l I M.zf reg.isCardinal
  obtain ⟨X,p⟩ := ZF.exists_powerSet M.zf H
  refine ⟨H,X,p,ZF.h_transitive_l I M.zf d,ZF.h_ordinal_l I M.zf reg.isLimitOrdinal d k,?_,?_⟩
  · intro A a
    obtain ⟨μ,m,u⟩ := ZF.hmem_size_l I M.zf ((d A).mp a)
    exact le_comp M.zf u ((h.2 _ (h.1.mem m)).mp m)
  exact fun _ s => ZFC.h_small_closed_l I M.zfc M.hw reg (h.1.transitive _ k _ M.lt) d s k

end

namespace Layer
variable {M : Scale (S := S) κ} (L : Layer M)
local notation "I" => pairing M.zfc
local notation "size" => S.CardinalLessOrEqual I
local notation "short" => SmallSet_d I κ
include L

theorem inside : S.MemberSubset L.H L.X := fun _ a => (L.power _).mpr (L.tr _ a)

theorem low : S.MemberSubset κ L.H := L.tr _ L.contains

theorem subset (a : S.MemberSubset A B) (b : S.mem B L.H) : S.mem A L.H :=
  L.close A (fun _ m => L.tr _ b _ (a _ m)) (M.sub a (L.bound _ b))

theorem cut (a : S.MemberSubset A κ) : S.mem A L.H := L.subset a L.contains

theorem small_sets (a : S.MemberSubset A L.H) (b : short A) : S.mem A L.H :=
  L.close _ a (M.bigger b)

theorem rule :
    Enforce M L.X (fun N => ∀ x, S.mem x N → S.mem x L.H → S.MemberSubset x N) :=
  downward M L.inside L.tr L.bound

end Layer

end Measurables
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
