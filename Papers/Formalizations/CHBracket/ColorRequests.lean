import Formalizations.CHBracket.ColorProjected
import Formalizations.CHBracket.CutRequirements

/-!
# From selected terminal assignments to a request at every node

Only the marked leaves require the colour constraint. The other
nodes receive the top value. The tree may consist of just one node.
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

set_predicate Select_d / select_m (W U B x y) in S :=
  ⟪(x ∈ W ∧ Formula.satisfies_extensionalEq_iff_eq(y,U)) ∨
    (x ∉ W ∧ Formula.satisfies_extensionalEq_iff_eq(y,B))⟫

include Z in
theoremₛ selection {L U B} (u : S.mem U L) (b : S.mem B L) (W N : S.Domain) :
    ∃ F, Fn0_d N L F ∧ ∀ x y, Rd_entry_d x y F → Select_d (S := S) W U B x y := by
  obtainₛ F,fn,g := ⟪x ∈ N ↦ y ∈ L | select_sat_l(W,U,B,x,y)⟫ using pairs
  case total =>
    intro x _
    by_cases m : S.mem x W
    · exact ⟨U,.inl ⟨m,rfl⟩⟩
    exact ⟨B,.inr ⟨m,rfl⟩⟩
  case unique =>
    rintro _ _ _ _ (⟨k,rfl⟩|⟨k,rfl⟩) (⟨m,rfl⟩|⟨m,rfl⟩) <;> first | rfl | contradiction
  case bound =>
    rintro _ _ _ (⟨_,rfl⟩|⟨_,rfl⟩)
    · exact u
    exact b
  exact ⟨F,fn0_of_function_l kp fn,fun _ _ h => ((g _ _).mp h).2⟩



namespace Lifted.Tables
variable {T : Lifted S κ w} (C : T.Tables)
variable {i j p q a b d e f r s x y : S.Domain}
variable (π : Hom C.marking)
variable {N E I D B F U V A : S.Domain}
variable {H K W X : S.Domain} (c : T.Paint d)
open Palette

structure Tree {T : Lifted S κ w} (C : T.Tables) (N E I D : S.Domain) : Prop where
  fin : Finite_d (pairing T.W.zfc) w N
  cuts : Fn0_d N C.J I
  nodes : Fn0_d N C.D D
  level : ∀ x i e, Rd_entry_d x i I → Rd_entry_d x e D → C.source.Level i e
  cut : ∀ x y i f e, Rd_entry_d x y E → Rd_entry_d x i I → Rd_entry_d x f D →
    Rd_entry_d y e D → C.source.Cut i e f
  inc : ∀ x y i j, Rd_entry_d x y E → Rd_entry_d x i I → Rd_entry_d y j I → S.mem i j

def Selected (C : T.Tables) (W I D V : S.Domain) :=
  ∀ x i e, S.mem x W → Rd_entry_d x i I → Rd_entry_d x e D → i = T.κ₁ ∧ C.source.Has e ∧ S.mem e V

theorem requests (h : C.Colours π c H) (s : S.MemberSubset K d)
    (g : C.source.Sum H K V) (t : C.Tree N E I D) (l : C.Selected W I D V) :
    ∃ U B, C.Band c K U ∧ π.Requests T.D.U N E I D B ∧
      ∀ x A, S.mem x W → Rd_entry_d x A B → A = U := by
  obtain ⟨U,_,u⟩ := C.band c s
  obtain ⟨B,b,v⟩ := selection T.W.zfc ((π.input _).mpr (C.target.band_open u))
    ((π.input _).mpr C.target.top) W N
  refine ⟨U,B,u,⟨t.cuts,t.nodes,b,t.level,?_,t.cut⟩,?_⟩
  · intro x i e A r p a
    rcases v x A a with ⟨m,rfl⟩ | ⟨_,rfl⟩
    · obtain ⟨rfl,_,w⟩ := l _ _ _ m r p
      exact C.colour_hit π c h s u g w
    exact π.top_hit C.target_closed (t.nodes.bound_l p).2 _
  intro x A m a
  exact (v x A a).elim And.right fun z => (z.1 m).elim

end Lifted.Tables
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
