import Formalizations.CHBracket.CutRequirements
import Formalizations.CHBracket.CutFiniteTree

/-!
# The Boolean part of simultaneous extension

Every node has a value below its mark and its request, lying above
the node after applying the homomorphism. At any node the projection
to the first cut contains the first coordinate. Each value is computed
in the second ultrapower.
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
variable {J i j p q a b c x y : S.Domain}

namespace Hom
variable {P Q : System S J} {m : Marking P Q} (π : Hom m)
variable {U V W A X Y F G H d e r : S.Domain}
variable {N E I D B : S.Domain}

def Labelling (Y N E I D B F : S.Domain) : Prop :=
  Fn0_d N π.dom F ∧
    (∀ x i d A U, Rd_entry_d x i I → Rd_entry_d x d D → Rd_entry_d x A B →
      Rd_entry_d x U F → π.Refines Y i d A U) ∧
    ∀ x y i U V, Rd_entry_d x y E → Rd_entry_d x i I →
      Rd_entry_d x U F → Rd_entry_d y V F →
        Backward.Continuation_d (S := S) Q.B Q.R Q.L i U V

theorem simultaneous (c : Q.Closed Y) (hw : S.IsOmega w) (t : π.Requests Y N E I D B)
    (fin : Finite_d (pairing P.z) w N) {α} (o : S.IsOrdinal α) (s : S.MemberSubset J α)
    (r : ∀ x y i j, Rd_entry_d x y E → Rd_entry_d x i I → Rd_entry_d y j I → S.mem i j) :
    ∃ F, π.Labelling Y N E I D B F :=
  π.realize c hw t (Backward.finite_founded P.z hw fin o s t.cuts r)
    (Backward.finite_branching P.z fin)

theorem labels (g : π.Labelling Y N E I D B F) (t : π.Requests Y N E I D B)
    (v : Rd_entry_d x d D) (u : Rd_entry_d x U F) : S.mem U Y ∧ Q.Open U ∧
      ∃ V, π.Maps U V ∧ S.mem d V := by
  have k := (g.1.bound_l u).1
  obtain ⟨i,_,h⟩ := t.cuts.2.1 _ k
  obtain ⟨A,_,a⟩ := t.goals.2.1 _ k
  obtain ⟨l,r,_,q⟩ := (g.2.1 x i d A U h v a u).1
  exact ⟨l,r,q⟩

theorem over_root (k : S.mem i J) (id : m.Identifies i)
    (g : π.Labelling Y N E I D B F) (t : π.Requests Y N E I D B)
    (v : Rd_entry_d x d D) (u : Rd_entry_d x U F) (a : P.Cut i d e) (b : m.Maps e p)
    (pr : Q.Pr i U W) : S.mem p W := by
  obtain ⟨_,_,V,l,r⟩ := π.labels g t v u
  exact π.project_root k id l pr r a b

end Hom

namespace Lifted.Tables
variable {T : Lifted S κ w} (C : T.Tables) (π : Hom C.marking)
variable {N E I D B F d r s U W : S.Domain}

theorem finite_assignments (t : π.Requests T.D.U N E I D B)
    (fin : Finite_d (pairing T.W.zfc) w N)
    (l : ∀ x y i j, Rd_entry_d x y E → Rd_entry_d x i I → Rd_entry_d y j I → S.mem i j) :
    ∃ F, π.Labelling T.D.U N E I D B F := by
  have sub : S.MemberSubset C.J T.κ₂ := by
    intro i m
    exact ((C.scope i).mp m).2.elim (fun e => e.symm ▸ T.move₂)
      (fun h => T.second.ord.transitive _ T.move₂ _ h)
  exact π.simultaneous C.target_closed T.hw t fin T.second.ord sub l

theorem first_coordinate (g : π.Labelling T.D.U N E I D B F)
    (t : π.Requests T.D.U N E I D B) (v : Rd_entry_d x d D)
    (b : KPair_d S d r s) (u : Rd_entry_d x U F) (pr : C.target.Pr κ U W) :
    S.mem r W := by
  have m := (t.product.bound_l v).2
  obtain ⟨e,l⟩ := C.source.cut C.begin_mem m
  obtain ⟨a,p,_⟩ := C.cut_coordinates C.begin_mem m b l
  exact π.over_root C.begin_mem C.identifies g t v u l (C.initial_map (C.source.level l) p) pr

end Lifted.Tables
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
