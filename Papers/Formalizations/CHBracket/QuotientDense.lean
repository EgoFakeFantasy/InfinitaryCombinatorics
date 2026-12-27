import Formalizations.CHBracket.QuotientRoot

/-!
# Density and uniform bounds at a generic root

A dense ground set remains dense in the quotient. Conversely if
a ground set has no surviving element, a single member of the
generic excludes all its elements. The set can be arbitrarily large.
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

set_predicate RootOf_d / rootOf_m (F X a) in S :=
  ⟪∃ p ∈ X, rd_entry0_sat_l(p,a,F)⟫

namespace Root
variable (ρ : Root (S := S) B R D V F) (u : Generic_d S B R B G)
include Z ρ u

theoremₛ survives (s : Live F G p)
    (t : ∀ q, S.mem q D → Rd_entry_d q p V → ∃ r, S.mem r D ∧ Rd_entry_d r q V ∧ S.mem r X) :
    ∃ q, Live F G q ∧ Rd_entry_d q p V ∧ S.mem q X := by
  obtain ⟨a,i,k⟩ := s
  obtainₛ Y, y := ⟪b ∈ B | ∃ q ∈ X, rd_entry0_sat_l(q,b,F) ∧ rd_entry0_sat_l(q,p,V)⟫
  obtain ⟨b,m,h⟩ := u.meets a k Y (by
    intro c w
    obtain ⟨q,j,l⟩ := ρ.lift p _ _ i w.1 w.2.2
    obtain ⟨r,o,e,n⟩ := t q (ρ.graph.bound_l j).1 l
    obtain ⟨v,f⟩ := ρ.total o
    have v' := (ρ.graph.bound_l f).2
    have ne : v ≠ B := fun eq => KP.mem_irrefl_d kp B (eq ▸ v')
    exact ⟨v,⟨v',ne,ρ.mono _ _ _ _ f j e⟩,(y v).mpr ⟨v',r,n,f,
      ρ.order.2.1 _ o _ (ρ.graph.bound_l j).1 _ (ρ.graph.bound_l i).1 e l⟩⟩)
  obtain ⟨_,q,l,r,v⟩ := (y _).mp h
  exact ⟨q,⟨b,r,m⟩,v,l⟩

theorem uniform (h : ∀ p, S.mem p X → ¬ Live F G p) :
    ∃ g, G g ∧ ∀ p, S.mem p X → ¬ BelowRoot_d (S := S) R F p g := by
  let η := ((Definable.nilEnv F).push F).push X
  let φ : UnarySchema 2 := { code := closedₛ rootOf_m (.bound 2) (.bound 1) .newest }
  have defn : Defined_d S (RootOf_d (S := S) F X) :=
    ⟨2,φ,η,fun a => readₛ rootOf_sat_l Z.1 (η.push a) (.bound 2) (.bound 1) .newest⟩
  rcases generic_decide_l ρ.base (ZFC.models_zf_l Z) u defn with ⟨a,k,p,m,t⟩ | ⟨g,k,n⟩
  · exact (h p m ⟨a,t,k⟩).elim
  refine ⟨g,k,?_⟩
  rintro p o ⟨a,t,e⟩
  have v := (ρ.graph.bound_l t).2
  have ne : a ≠ B := fun eq => KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l Z)) B (eq ▸ v)
  exact n a ⟨v,ne,e⟩ ⟨p,o,t⟩

theoremₛ comparison {U} (h : ∀ p, S.mem p X → Live F G p → S.mem p U) :
    ∃ g, G g ∧ ∀ p, S.mem p X → BelowRoot_d (S := S) R F p g → S.mem p U := by
  obtainₛ Y, t := ⟪p ∈ X | p ∉ U⟫
  obtain ⟨g,l,k⟩ := ρ.uniform Z u (X := Y) (by
    intro p b s
    obtain ⟨m,n⟩ := (t p).mp b
    exact n (h _ m s))
  exact ⟨g,l,fun p b s => by_contra fun n => k p ((t p).mpr ⟨b,n⟩) s⟩

end Root
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
