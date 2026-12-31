import Formalizations.CHBracket.CutGeneric
import Formalizations.CHBracket.CutSimultaneous

/-!
# Continuations for every successor over one earlier generic

A node may be followed by any of its children over the same
initial generic. At the root it suffices for the generic to contain
the first coordinate. The number of children can be nonstandard.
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

namespace Lifted.Tables
variable {T : Lifted S κ w} (C : T.Tables)
variable {i j p q a b d e f r s x y : S.Domain}
variable (π : Hom C.marking)
variable {N E I D B F U V A : S.Domain}

def Admissible (Y : T.M₂.X.Domain) (G : T.M₂.X.Domain → Prop) (i : S.Domain) :=
  C.target.Segment i Y.val ∧ Generic_d T.M₂.X Y (T.D.j T.R) Y G

def Enters (G : T.M₂.X.Domain → Prop) (i j d V : S.Domain) :=
  ∃ b, T.M₂.Points G b ∧ ∃ z p, C.marking.Maps d p ∧ C.target.Level j z ∧
    S.mem z V ∧ C.target.Le z p ∧ C.target.Cut i z b

variable (t : π.Requests T.D.U N E I D B) (g : π.Labelling T.D.U N E I D B F)
include t g

theorem step (k : S.mem i C.J) (m : S.mem j C.J) (ij : i = j ∨ S.mem i j)
    (v : Rd_entry_d y j I) (u : Rd_entry_d y d D) (h : Rd_entry_d y V F)
    {Y G} (gen : C.Admissible Y G i) (ga : T.M₂.Points G a)
    (hit : ∀ W, C.target.Pr i V W → S.mem a W) : C.Enters G i j d V := by
  obtain ⟨A,_,z⟩ := t.goals.2.1 y (t.cuts.bound_l v).1
  obtain ⟨⟨l,o,r,_⟩,_,p,W,b,c,s'⟩ := g.2.1 y j d A V v u z h
  have level := t.level y j d v u
  have pl := C.target.level (C.marking.preserves _ m _ _ _ _ b b (C.source.self level))
  obtain ⟨X,n⟩ := C.target.projection i V
  obtain ⟨a',d',q,hq,eq,rq,yq⟩ := C.enter k m ij l o r pl c s' n (hit X n)
    (C.target_meets Y gen.1 gen.2) ga
  exact ⟨a',d',q,p,b,hq,eq,rq,yq⟩

theorem across (inc : ∀ x y i j, Rd_entry_d x y E → Rd_entry_d x i I →
    Rd_entry_d y j I → S.mem i j) (v : Rd_entry_d x i I) (u : Rd_entry_d x U F)
    {Y G} (gen : C.Admissible Y G i)
    (hit : ∃ p, T.M₂.Points G p ∧ S.mem p U) :
    ∀ y j e V, Rd_entry_d x y E → Rd_entry_d y j I → Rd_entry_d y e D →
      Rd_entry_d y V F → C.Enters G i j e V := by
  obtain ⟨a,ga,l⟩ := hit
  intro y j e V xy h r k
  obtain ⟨W,m,p,s'⟩ := g.2.2 x y i U V xy v u k
  have i' := (t.cuts.bound_l v).2
  have j' := (t.cuts.bound_l h).2
  refine C.step π t g i' j' (.inr (inc _ _ _ _ xy v h)) h r k gen ga ?_
  intro W' w'
  have eq := C.target.pr_unique i' ((π.labels g t r k).2.1) ⟨m,p⟩ w'
  exact eq ▸ s' a l

theorem from_first (v : Rd_entry_d x i I) (u : Rd_entry_d x d D)
    (b : KPair_d S d r s) (h : Rd_entry_d x U F)
    {Y G} (gen : C.Admissible Y G κ) (hit : T.M₂.Points G r) : C.Enters G κ i d U := by
  have k := (t.cuts.bound_l v).2
  exact C.step π t g C.begin_mem k ((C.scope _).mp k).1 v u h gen hit
    (fun _ pr => C.first_coordinate π g t u b h pr)

end Lifted.Tables
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
