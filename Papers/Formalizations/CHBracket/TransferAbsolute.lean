import Formalizations.CHBracket.TransferTests

/-!
# Absoluteness of a certificate with specified graph

The outer existential quantifier for the graph is kept inside the
model under consideration. For a given graph all auxiliary witnesses
are entries in one of three tables, so transitivity suffices.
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

open Transfer
namespace TransitiveModel
variable (M : TransitiveModel S)
variable {x i s U : S.Domain}

theorem edge_val {F : M.X.Domain} (k : Rd_entry_d x U F.val) : S.mem U M.U := by
  obtain ⟨p,b,a⟩ := k
  exact (KPair_d.mem_l S b M.tr (M.down F.property a)).2

theorem stamp (I D F x i s V : M.X.Domain) :
    Stamp_d (S := M.X) I D F x i s V ↔
      Stamp_d (S := S) I.val D.val F.val x.val i.val s.val V.val := by
  refine and_congr (M.entry x i I) (and_congr (M.entry x s D) (and_congr (M.entry x V F) ?_))
  constructor
  · intro t U k
    let u : M.X.Domain := ⟨U,M.edge_val k⟩
    exact congrArg Subtype.val (t u ((M.entry x u F).mpr k))
  intro t U k
  exact Subtype.ext (t _ ((M.entry x U F).mp k))

theorem of_stamp {I D F x : M.X.Domain}
    (h : Stamp_d (S := S) I.val D.val F.val x.val i s U) :
    ∃ j r V, Stamp_d (S := M.X) I D F x j r V ∧ j.val = i ∧ r.val = s ∧ V.val = U :=
  ⟨⟨i,M.edge_val h.1⟩,⟨s,M.edge_val h.2.1⟩,⟨U,M.edge_val h.2.2.1⟩,
    (M.stamp ..).mpr h,rfl,rfl,rfl⟩

theorem cert (k B R L γ A K N E I D W z t F : M.X.Domain) :
    Cert_d (S := M.X) k B R L γ A K N E I D W z t F ↔
    Cert_d (S := S) k.val B.val R.val L.val γ.val A.val K.val N.val E.val
      I.val D.val W.val z.val t.val F.val := by
  constructor
  · intro h x m
    let a : M.X.Domain := ⟨x,M.down N.property m⟩
    obtain ⟨i,s,V,o,l,r,c,b⟩ := h a m
    refine ⟨i.val,s.val,V.val,(M.stamp ..).mp o,(M.regular ..).mp l,
      (M.access ..).mp r,fun y => (M.coloured ..).mp (c y),?_⟩
    intro y n e
    let v : M.X.Domain := ⟨y,M.down N.property n⟩
    obtain ⟨j,u,U,p,w⟩ := b v n ((M.entry a v E).mpr e)
    exact ⟨j.val,u.val,U.val,(M.stamp ..).mp p,(M.proceed ..).mp w⟩
  intro h x m
  obtain ⟨i,s,V,o,l,r,c,b⟩ := h x.val m
  obtain ⟨i',s',V',o',rfl,rfl,rfl⟩ := M.of_stamp (I := I) (D := D) (F := F) (x := x) o
  refine ⟨i',s',V',o',(M.regular ..).mpr l,(M.access ..).mpr r,fun y => (M.coloured ..).mpr (c y),?_⟩
  intro y n e
  obtain ⟨j,u,U,p,w⟩ := b y.val n ((M.entry ..).mp e)
  obtain ⟨j',u',U',p',rfl,rfl,rfl⟩ := M.of_stamp (I := I) (D := D) (F := F) (x := y) p
  exact ⟨j',u',U',p',(M.proceed ..).mpr w⟩

end TransitiveModel
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
