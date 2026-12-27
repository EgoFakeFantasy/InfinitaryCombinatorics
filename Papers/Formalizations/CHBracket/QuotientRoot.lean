import Formalizations.CHBracket.ColorReduction

/-!
# Quotients over a root generic

A root map is a monotone surjection onto its range with exact
lifting below each condition. All the posets and the graph are sets
in the same ambient model. The generic may be external to it.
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

variable {B R D V F X L p q r a b c g : S.Domain} {G : S.Domain → Prop}

structure Root (B R D V F : S.Domain) : Prop where
  base : Cond_order_d S B R B
  order : Poset_d (S := S) D V
  graph : Fn0_d D B F
  mono : ∀ p q a b, Rd_entry_d p a F → Rd_entry_d q b F → Rd_entry_d p q V → Rd_entry_d a b R
  lift : ∀ p a b, Rd_entry_d p a F → S.mem b B → Rd_entry_d b a R →
    ∃ q, Rd_entry_d q b F ∧ Rd_entry_d q p V

def Live (F : S.Domain) (G : S.Domain → Prop) (p : S.Domain) :=
  ∃ a, Rd_entry_d p a F ∧ G a

set_predicate BelowRoot_d / belowRoot_m (R F p g) in S :=
  ⟪∃ a, rd_entry0_sat_l(p,a,F) ∧ rd_entry0_sat_l(a,g,R)⟫

namespace Root
variable (ρ : Root (S := S) B R D V F)
include ρ

theorem total (t : S.mem p D) : ∃ a, Rd_entry_d p a F := by
  obtain ⟨a,_,h⟩ := ρ.graph.2.1 _ t
  exact ⟨a,h⟩

theorem unique (x : Rd_entry_d p a F) (y : Rd_entry_d p b F) : a = b :=
  ρ.graph.2.2 _ (ρ.graph.bound_l x).1 _ (ρ.graph.bound_l x).2 _ (ρ.graph.bound_l y).2 x y

theorem has (s : Live F G p) : S.mem p D := (ρ.graph.bound_l s.choose_spec.1).1

theorem at_root (t : Rd_entry_d p a F) : Live F G p ↔ G a :=
  ⟨fun ⟨_,u,m⟩ => ρ.unique u t ▸ m,fun h => ⟨a,t,h⟩⟩

theorem upward (u : Generic_d S B R B G) (s : Live F G p) (t : S.mem q D)
    (l : Rd_entry_d p q V) : Live F G q := by
  obtain ⟨a,i,k⟩ := s
  obtain ⟨b,j⟩ := ρ.total t
  exact ⟨b,j,u.upward _ _ k (ρ.graph.bound_l j).2 (ρ.mono _ _ _ _ i j l)⟩

theorem lower (t : S.mem q D) (l : Rd_entry_d q p V)
    (u : BelowRoot_d (S := S) R F p g) (m : S.mem g B) : BelowRoot_d (S := S) R F q g := by
  obtain ⟨b,e⟩ := ρ.total t
  obtain ⟨a,k,o⟩ := u
  exact ⟨b,e,ρ.base.trans _ _ _ (ρ.graph.bound_l e).2 (ρ.graph.bound_l k).2 m
    (ρ.mono _ _ _ _ e k l) o⟩

theorem strengthen (u : Generic_d S B R B G) (s : Live F G p) (m : G g) :
    ∃ q, Live F G q ∧ Rd_entry_d q p V ∧ BelowRoot_d (S := S) R F q g := by
  obtain ⟨a,h,k⟩ := s
  obtain ⟨b,t,e,l⟩ := u.directed _ _ k m
  obtain ⟨q,i,j⟩ := ρ.lift p _ _ h (u.proper _ t).1 e
  exact ⟨q,⟨b,i,t⟩,j,b,i,l⟩

end Root
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
