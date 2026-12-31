import Formalizations.CHBracket.TransferPairing
import Formalizations.CHBracket.CutSimultaneous
import Formalizations.CHBracket.CutContinuation

/-!
# Reading the Boolean recursion as an internal density certificate

For each earlier condition we first enter the value in the whole
second poset, strengthen to the marked condition and then restrict
to the required child level. The result still belongs to the value.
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
open Transfer
variable {N E I D W A K H U V Z' : S.Domain}

namespace Pattern
variable {C} (t : C.Pattern b N E I D W)
include t
variable {π : Hom C.marking} {P F B v u z W' : S.Domain}
    (along : ∀ x e, Rd_entry_d x e P → Paired T D r a x e)
    (req : π.Requests T.D.U N E I P B) (lab : π.Labelling T.D.U N E I P B F)
include along req lab

theorem reach (k : S.mem i C.J) (n : S.mem j C.J) (ij : i = j ∨ S.mem i j)
    (m : Rd_entry_d x j I) (l : Rd_entry_d x s D) (h : Rd_entry_d x V F)
    (pr : C.target.Pr i V W') (g : S.mem u W') (o : C.target.Level i p) (e : C.target.Le p u) :
    Reach_d (S := S) T.κ₂ T.second.B T.second.R T.second.L (T.σ j) (T.σ s) V p := by
  have mx := (req.cuts.bound_l m).1
  obtain ⟨d,mem,d'⟩ := req.product.2.1 _ mx
  obtain ⟨s',mt,pair⟩ := t.column along l d'
  obtain ⟨A,_,z⟩ := req.goals.2.1 x mx
  obtain ⟨⟨_,op,early,_⟩,_,q,Y,b,v,sub⟩ := lab.2.1 x j d A V m d' z h
  have level := req.level x j d m d'
  have pl := C.target.level (C.marking.preserves _ n _ _ _ _ b b (C.source.self level))
  have hat := (C.maps mem pair).mp b
  obtain ⟨y,yv,yp⟩ := (pr.2 _ (pr.1 _ g)).mp g _ o.1 e _ o.1 (C.target.self o)
  obtain ⟨w,dw,wy,wq⟩ := C.target.extend_value v (sub _ yv)
  obtain ⟨w',c⟩ := C.target.cut n dw
  have pc := C.target.inherits k n ij o
  have w'p := C.target.least c pc (C.target.trans dw (op.1 _ yv) o.1 wy yp)
  have w'q := C.target.least c pl wq
  have w's := T.second.trans c.1 hat.1 (T.σ_condition mt.1) w'q hat.2.1
  have a := (t.nodes.bound_l l).2
  exact ⟨w',early _ (op.2.1 _ yv _ dw wy) _ c.1 c,(C.level₂ n).mp (C.target.level c),
    T.second.trans c.1 (T.σ_condition mt.1) (T.σ_condition a) w's ((T.σ_order mt.1 a).mp mt.2.1),w'p⟩

theorem access (m : Rd_entry_d x i I) (l : Rd_entry_d x s D) (h : Rd_entry_d x U F) :
    Access_d (S := S) T.κ₂ T.second.B T.second.R T.second.L T.κ₁ r (T.σ i) (T.σ s) U := by
  have k := (req.cuts.bound_l m).2
  obtain ⟨d,_,d'⟩ := req.product.2.1 _ (req.cuts.bound_l m).1
  obtain ⟨_,_,pair⟩ := t.column along l d'
  obtain ⟨V,v⟩ := C.target.projection κ U
  have g := C.first_coordinate π lab req d' pair h v
  intro p _ u e
  rw [← T.σ_root] at u
  exact t.reach along req lab C.begin_mem k ((C.scope _).mp k).1 m l h v g ((C.level₂ C.begin_mem).mpr u) e

theorem proceed (m : Rd_entry_d x i I) (h : Rd_entry_d x U F)
    (edge : Rd_entry_d x y E) (n : Rd_entry_d y j I)
    (l : Rd_entry_d y s D) (f : Rd_entry_d y V F) :
    Proceed_d (S := S) T.κ₂ T.second.B T.second.R T.second.L (T.σ i) U (T.σ j) (T.σ s) V := by
  have k := (req.cuts.bound_l m).2
  have k' := (req.cuts.bound_l n).2
  obtain ⟨W,u,v,w⟩ := lab.2.2 _ _ _ _ _ edge m h f
  intro p a b
  exact t.reach along req lab k k' (.inr (t.inc _ _ _ _ edge m n)) n l f
    ⟨u,v⟩ (w p a) ((C.level₂ k).mpr b) (T.second.refl b.1)

end Pattern
end Lifted.Tables
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
