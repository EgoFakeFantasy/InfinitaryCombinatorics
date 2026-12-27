import Formalizations.CHBracket.TreeGradesTop
import Formalizations.CHBracket.MixedRootOrder

/-!
# Closed formulas for the canonical split and its preservation

Both formulas are uniform in the generic extension. The naturals and
the alphabet are specified there by their defining properties.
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

variable {κ X Y A B R C Q : S.Domain}
namespace Protected
variable {α β γ δ η i j a b c d e f g k m n p q r s t u v w x y z
  D V W F G L H N J K T U O E : S.Domain}
open InfinitaryCombinatorics.CountableSupport.BinaryTree
variable {o h l M N₀ X₀ n' m' p' q' s' t' x' y' a' b' : S.Domain}
local_alias "perfect" => BinaryTree.Perfect_d pairs w B X
local_alias "treeOrder" => BinaryTree.Order pairs w B X A T false
local_alias "len" => S.IsSequenceOfLength pairs

section
variable (I : kpair_convention_l.Interpretation S)

set_predicate Canonical_d / treeCanonical_m (p q r) in S using I :=
  ⟪∃ w B, Formula.satisfies_isOmega_iff(w) ∧ BinaryTree.two_sat_l(B) ∧ splitPair_sat_l(w,B,p,q,r)⟫

set_predicate Initial_d / treeInitial_m (A p q) in S using I :=
  ⟪∃ r ∈ A, treeCanonical_sat_l(p,q,r)⟫

set_predicate Retain_d / treeRetain_m (m p q) in S using I :=
  ⟪∃ w B, Formula.satisfies_isOmega_iff(w) ∧ BinaryTree.two_sat_l(B) ∧
    protectedKeeps_sat_l(w,B,m,p,q)⟫

end

def canonical : UnarySchema 2 where
  code := closedₛ treeCanonical_m (.bound 2) (.bound 1) .newest

def initial : UnarySchema 2 where
  code := closedₛ treeInitial_m (.bound 2) (.bound 1) .newest

def retain : UnarySchema 2 where
  code := closedₛ treeRetain_m (.bound 2) (.bound 1) .newest

include Z

theoremₛ canonical_iff (η : Env S 2) (v : S.Domain) : canonical.denote η v ↔
    Canonical_d pairs (η.bound 1) (η.bound 0) v :=
  (canonical.denote_iff η v).trans (treeCanonical_sat_l pairs Z.1 (η.push v)
    (.bound 2) (.bound 1) .newest)

theoremₛ initial_iff (η : Env S 2) (v : S.Domain) : initial.denote η v ↔
    Initial_d pairs (η.bound 1) (η.bound 0) v :=
  (initial.denote_iff η v).trans (treeInitial_sat_l pairs Z.1 (η.push v)
    (.bound 2) (.bound 1) .newest)

theoremₛ retain_iff (η : Env S 2) (v : S.Domain) : retain.denote η v ↔
    Retain_d pairs (η.bound 1) (η.bound 0) v :=
  (retain.denote_iff η v).trans (treeRetain_sat_l pairs Z.1 (η.push v)
    (.bound 2) (.bound 1) .newest)

theoremₛ canonical_at (hw : S.IsOmega w) (f : perfect p) :
    Canonical_d pairs p q r ↔ Pair_d pairs w B p q r := by
  refine ⟨?_,fun j => ⟨w,B,hw,f.1,j⟩⟩
  rintro ⟨u,H,hu,h,j⟩
  obtain rfl := Structure.IsOmega.eq_l Z.1 hu hw
  obtain rfl := BinaryTree.two_unique Z h f.1
  exact j

theoremₛ retain_at (hw : S.IsOmega w) (f : perfect p) :
    Retain_d pairs m p q ↔ Keeps_d pairs w B m p q := by
  refine ⟨?_,fun j => ⟨w,B,hw,f.1,j⟩⟩
  rintro ⟨u,H,hu,h,j⟩
  obtain rfl := Structure.IsOmega.eq_l Z.1 hu hw
  obtain rfl := BinaryTree.two_unique Z h f.1
  exact j

end Protected
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
