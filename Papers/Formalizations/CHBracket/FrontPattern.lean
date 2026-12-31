import Formalizations.CHBracket.FrontGrafts
import Formalizations.CHBracket.TransferPattern

/-!
# Patterns for finite transfer with arbitrary designated leaves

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

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}

namespace Lifted
variable (T : Lifted S κ w) {i j p q r a b c : S.Domain}
namespace Tables
variable {T : Lifted S κ w} (C : T.Tables)
variable {N E I D W A K H U V X Y Z' F s t m n x y z : S.Domain}
variable {g₀ : Grades T.first w}
open Packing

structure Layout (g₀ : Grades T.first w) (a U N E I D H : S.Domain) : Prop where
  pattern : ∀ W, S.MemberSubset W N → (∀ x i, S.mem x W → Rd_entry_d x i I → i = T.κ₁) →
    C.Pattern a N E I D W
  fin : Finite_d (pairing T.W.zfc) w N
  roots : ∀ x s, Rd_entry_d x s D → T.first.Cut κ s a
  nodes : Fn0_d N T.first.B D
  terminal : ∀ x s, Rd_entry_d x T.κ₁ I → Rd_entry_d x s D →
    ∃ B, Rd_entry_d s B U ∧ ∀ z, ¬ S.mem z B
  grafts : Grafts T.first N E I D H
  realize : ∀ p A, Rd_entry_d p A U → ∃ x, S.mem x N ∧
    ∀ q, Rd_entry_d x q H → g₀.Save A p q

theorem layout (v : g₀.Branches κ a A U) (ha : T.ground.Has a) (comb : T.first.Combines) :
    ∃ N E I D H, C.Layout g₀ a U N E I D H := by
  obtain ⟨N,V,e⟩ := v.number
  obtain ⟨E,I,D,H,h⟩ := e.diagram (J := C.J) (fun _ l b => (C.scope _).mpr ⟨l,b⟩)
  refine ⟨N,E,I,D,H,?_,e.fin,fun _ _ m => h.root m,h.nodes,
    fun _ _ i m => h.leaf i m,h.grafts comb,?_⟩
  · intro W w' j
    exact ⟨e.fin,e.sub,h.edges.1,h.cuts,h.nodes,ha,fun _ _ l => h.root l,
      fun _ _ _ i s => h.level i s,fun _ _ _ _ _ r l d t => h.cut r l d t,
      fun _ _ _ _ r l d => h.strict r l d,w',j⟩
  intro p A m
  obtain ⟨x,hx,d⟩ := e.has_node m
  exact ⟨x,hx,fun _ l => h.save d l⟩

end Tables
end Lifted
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
