import Formalizations.CHBracket.CutTables
import Formalizations.CHBracket.TransferTests

/-!
# A finite pattern of restrictions in the first copy

Number the nodes by natural numbers in the ambient model. Their
levels and conditions need not be small ordinals. Every node has
the same restriction to the common root. Edges are directed from
the earlier to the later cut.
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

structure Pattern {T : Lifted S κ w} (C : T.Tables) (b N E I D W : S.Domain) : Prop where
  fin : Finite_d (pairing T.W.zfc) w N
  indices : S.MemberSubset N w
  edges : ∀ z, S.mem z E → ∃ x, S.mem x N ∧ ∃ y, S.mem y N ∧ KPair_d S z x y
  cuts : Fn0_d N C.J I
  nodes : Fn0_d N T.first.B D
  base : T.ground.Has b
  root : ∀ x s, Rd_entry_d x s D → T.first.Cut κ s b
  level : ∀ x i s, Rd_entry_d x i I → Rd_entry_d x s D → T.first.Level i s
  cut : ∀ x y i r s, Rd_entry_d x y E → Rd_entry_d x i I → Rd_entry_d x r D →
    Rd_entry_d y s D → T.first.Cut i s r
  inc : ∀ x y i j, Rd_entry_d x y E → Rd_entry_d x i I → Rd_entry_d y j I → S.mem i j
  chosen : S.MemberSubset W N
  last : ∀ x i, S.mem x W → Rd_entry_d x i I → i = T.κ₁



namespace Pattern
variable {C} (t : C.Pattern b N E I D W)
include t

theorem short (h : S.mem x N) : S.mem x κ := T.W.ord.transitive _ T.wk _ (t.indices _ h)

theorem small : S.MemberSubset N T.A.U :=
  fun _ h => T.A.tr _ T.A.contains _ (t.short h)

theorem n : S.mem N T.A.U := T.M₁.finite T.hw t.fin t.small
theorem wmem : S.mem W T.A.U :=
  T.M₁.finite T.hw (ZF.finite_subset_l (pairing T.W.zfc) T.W.zf t.fin t.chosen)
    (fun x h => t.small _ (t.chosen x h))
theorem emem : S.mem E T.A.U := T.M₁.finite_relation T.hw t.fin t.fin t.small t.small t.edges
theorem imem : S.mem I T.A.U := T.M₁.finite_graph T.hw t.fin t.small t.cuts
  (fun _ _ h => T.inside ((C.scope _).mp (t.cuts.bound_l h).2).2)
theorem dmem : S.mem D T.A.U := T.M₁.finite_graph T.hw t.fin t.small t.nodes
  (fun _ _ h => T.A.image_down (T.first.small (t.nodes.bound_l h).2))

omit t in
theorem fixed (l : S.MemberSubset N w) (k : S.mem N T.A.U) : T.σ N = N := by
  let v : T.M₁.X.Domain := ⟨N,k⟩
  rw [← show (T.right.map v).val = T.σ N from T.σ_val v]
  exact T.right.fixed_subset (E := v) (d := ⟨_,T.A.tr _ T.A.contains _ T.wk⟩)
    T.fix_right T.wk T.W.ord l

theorem nfix : T.σ N = N := fixed t.indices t.n
theorem wfix : T.σ W = W := fixed (fun x h => t.indices _ (t.chosen x h)) t.wmem

theorem edge (u : S.mem x N) (v : S.mem y N) : Rd_entry_d x y (T.σ E) ↔ Rd_entry_d x y E := by
  have a := T.right.entry ⟨x,t.small _ u⟩ ⟨y,t.small _ v⟩ ⟨E,t.emem⟩
  rw [T.σ_val,T.σ_val,T.σ_val] at a
  change Rd_entry_d x y E ↔ Rd_entry_d (T.σ x) (T.σ y) (T.σ E) at a
  rw [T.σ_fix (t.short u),T.σ_fix (t.short v)] at a
  exact a.symm

theorem cut_image (v : Rd_entry_d x i I) : Rd_entry_d x (T.σ i) (T.σ I) := by
  obtain ⟨m,k⟩ := t.cuts.bound_l v
  have a := (T.right.entry ⟨_,t.small _ m⟩ ⟨_,T.inside ((C.scope _).mp k).2⟩ ⟨_,t.imem⟩).mp v
  rw [T.σ_val,T.σ_val,T.σ_val] at a
  exact T.σ_fix (t.short m) ▸ a

theorem node_image (v : Rd_entry_d x r D) : Rd_entry_d x (T.σ r) (T.σ D) := by
  obtain ⟨m,k⟩ := t.nodes.bound_l v
  have a := (T.right.entry ⟨_,t.small _ m⟩ ⟨_,T.A.image_down (T.first.small k)⟩ ⟨_,t.dmem⟩).mp v
  rw [T.σ_val,T.σ_val,T.σ_val] at a
  exact T.σ_fix (t.short m) ▸ a

end Pattern
end Lifted.Tables
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
