import LaverCone
import GroupwiseLaws
import CategoryAdvance

/-! A common subtree criterion for Miller and Laver forcing. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace GroupwiseTrees
open YesMetaZFC.SetTheory.Descriptive YesMetaZFC.SetTheory.Combinatorics
open Characteristics.Groupwise
variable {w A T B R S p q r x y t s v u n a b i k m f g H D E J X Y L j z P F Q C W κ γ δ α : M.Domain}

/-- The two tree forcings share the following pruning argument.
A Miller subtree remains a condition if every old splitting
node retained in it still splits there. -/
structure Pruning (I : kpair_convention_l.Interpretation M) (w A T B R S : M.Domain) : Prop where
  miller : Miller.Poset_d I w B R S
  incl : M.MemberSubset A B
  edge : ∀ p q, Entry_d M p q T ↔ M.mem p A ∧ M.mem q A ∧ M.MemberSubset p q
  cone : ∀ p t, M.mem p A → M.mem t p → ∃ q, M.mem q A ∧ Miller.Narrow_d M p t q
  prune : ∀ p q, M.mem p A → M.mem q B → M.MemberSubset q p →
    (∀ t, M.mem t q → Miller.Split_d I w p t → Miller.Split_d I w q t) → M.mem q A

theoremₛ miller_pruning (hw : M.IsOmega w) (m : Miller.Poset_d pairs w A T S) :
    Pruning pairs w A T A T S :=
  ⟨m,fun _ h => h,m.2.2.2,fun _ _ hp ht => Miller.cone Z hw m hp ht,fun _ _ _ h _ _ => h⟩

theoremₛ laver_pruning (hw : M.IsOmega w)
    (pos : TreeFactor.TreeOrder_d (M := M) Laver.test w A T S) :
    ∃ B R, Pruning pairs w A T B R S := by
  obtain_dep ⟨B,R,m⟩ := Laver.auxiliary Z hw pos
  refine ⟨B,R,m,fun _ hp => Laver.forget Z hw pos m hp,pos.2.2.2,
    fun _ _ hp ht => Laver.cone_at Z hw pos m hp ht,?_⟩
  intro p q hp hq sub keep
  obtain_dep ⟨words,tree,s,hs,guide,split⟩ := Laver.trees Z pos hp
  obtain_dep ⟨tq,⟨o,ho,_⟩,_⟩ := (m.2.1 q).mp hq
  have sq := Miller.reaches Z hw m hq ho (tree.1 s hs)
    (fun z hz _ => guide z (sub z hz))
  exact Laver.member Z pos ⟨words,tq,s,sq,fun z hz => guide z (sub z hz),
    fun t ht st => keep t ht (split t (sub t ht) st)⟩

theoremₛ tree (pos : Pruning pairs w A T B R S) (hp : M.mem p A) :
    Miller.MillerTree_d pairs w S p :=
  (pos.miller.2.1 p).mp (pos.incl p hp)

/-- A condition in a cone cannot omit its vertex. -/
theoremₛ vertex (hw : M.IsOmega w) (pos : Pruning pairs w A T B R S)
    (hp : M.mem p A) (ht : M.mem t S)
    (guide : ∀ x, M.mem x p → M.MemberSubset x t ∨ M.MemberSubset t x) : M.mem t p := by
  obtain_dep ⟨o,ho,_⟩ := (tree Z pos hp).2.1
  exact Miller.reaches Z hw pos.miller (pos.incl p hp) ho ht (fun x hx _ => guide x hx)

end GroupwiseTrees
end InfinitaryCombinatorics.CountableSupport
