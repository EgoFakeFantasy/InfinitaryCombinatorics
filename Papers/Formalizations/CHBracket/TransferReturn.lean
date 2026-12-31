import Formalizations.CHBracket.TransferGeneric
import Formalizations.CHBracket.ColorSeed
import Formalizations.CHBracket.TransferAbsolute
import Formalizations.CHBracket.TransferPattern

/-!
# Returning a common family in the first copy

Each node is reachable over the chosen root generic. After any node,
every immediate successor is reachable over the same earlier generic.
At selected nodes the returned conditions force the original colour
test at (i,κ) in the first ultrapower.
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
variable {i j p q a b d e r s x y : S.Domain}
open Transfer
variable {N E I D W A K H U V Z' : S.Domain}

namespace Pattern
variable {C : T.Tables} (t : C.Pattern b N E I D W) (c : T.Paint d)
    {G : S.Domain → Prop} {z u F : S.Domain}
    (f : S.mem F T.A.U)
    (ok : Cert_d (S := S) T.κ₁ T.first.B T.first.R T.first.L κ c.first K N E I D W z u F)

def Returned (T : Lifted S κ w) (c : T.Paint d) (G : S.Domain → Prop)
    (K N E I D W z : S.Domain) :=
  ∃ F, S.mem F T.A.U ∧
    (∀ x, S.mem x N → ∃ i s U, Stamp_d (S := S) I D F x i s U ∧
      Open_d (S := S) T.first.B T.first.R U ∧ T.Entered G κ i s U ∧
      (S.mem x W → Coloured_d (S := S) T.first.B T.first.R c.first z κ K U)) ∧
    (∃ u, G u ∧ Cert_d (S := S) T.κ₁ T.first.B T.first.R T.first.L κ c.first K N E I D W z u F) ∧
    ∀ x i s U, S.mem x N → Stamp_d (S := S) I D F x i s U →
      ∀ H, T.Earlier i H → (∃ p, T.M₁.Points H p ∧ S.mem p U) →
        ∀ y, S.mem y N → Rd_entry_d x y E → ∃ j r V, Stamp_d (S := S) I D F y j r V ∧
          T.Entered (T.M₁.Points H) i j r V

include t f ok

theorem first (gen : Generic_d S T.ground.B T.ground.R T.ground.B G) (g : G u) (m : S.mem x N) :
    ∃ i s U, Stamp_d (S := S) I D F x i s U ∧ Open_d (S := S) T.first.B T.first.R U ∧
      T.Entered G κ i s U ∧ (S.mem x W →
        Coloured_d (S := S) T.first.B T.first.R c.first z κ K U) := by
  obtain ⟨i,s,U,l,o,v,w,_⟩ := ok x m
  have i' := ((C.scope _).mp (t.cuts.bound_l l.1).2).2
  have s' := (t.nodes.bound_l l.2.1).2
  have u' := T.M₁.edge_val (F := ⟨_,f⟩) l.2.2.1
  exact ⟨i,s,U,l,o,T.enters T.start.2 i' u' s' (T.root_meets gen) g
    (fun _ h => v _ h.1 h),w⟩

theorem next_node (m : S.mem x N) (a : Stamp_d (S := S) I D F x i s U)
    {H} (v : T.Earlier i H) (g : ∃ p, T.M₁.Points H p ∧ S.mem p U)
    (n : S.mem y N) (e : Rd_entry_d x y E) :
    ∃ j r V, Stamp_d (S := S) I D F y j r V ∧ T.Entered (T.M₁.Points H) i j r V := by
  obtain ⟨p,h,b⟩ := g
  obtain ⟨i',_,U',l,o,_,_,z'⟩ := ok x m
  obtain rfl := (fn0_function_l T.W.kp t.cuts).1.2 _ _ _ l.1 a.1
  obtain rfl := a.2.2.2 _ l.2.2.1
  obtain ⟨j,r,V,k,w⟩ := z' _ n e
  have i' := ((C.scope _).mp (t.cuts.bound_l l.1).2).2
  have j' := ((C.scope _).mp (t.cuts.bound_l k.1).2).2
  have s' := (t.nodes.bound_l k.2.1).2
  have u' := T.M₁.edge_val (F := ⟨_,f⟩) k.2.2.1
  exact ⟨j,r,V,k,T.enters i' j' u' s' (T.earlier_meets v) h
    (fun q j e => w q (o.2.1 _ b _ j.1 e) j)⟩

theorem returned (gen : Generic_d S T.ground.B T.ground.R T.ground.B G) (g : G u) :
    Returned T c G K N E I D W z :=
  ⟨F,f,fun _ => t.first c f ok gen g,⟨u,g,ok⟩,fun _ _ _ _ m a _ v h _ => t.next_node c f ok m a v h⟩

end Pattern
end Lifted.Tables
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
