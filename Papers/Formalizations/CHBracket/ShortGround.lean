import Formalizations.CHBracket.TransferAbsolute

/-!
# Small sets in a short-sequence closed model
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
namespace TransitiveModel
variable (M : TransitiveModel S) {X Y E F i j x y : S.Domain}

theorem edge_key {F : M.X.Domain} (k : Rd_entry_d x y F.val) : S.mem x M.U := by
  obtain ⟨p,b,a⟩ := k
  exact (KPair_d.mem_l S b M.tr (M.down F.property a)).1

theorem range_mem (m : S.mem F M.U)
    (r : ∀ y, S.mem y Y ↔ ∃ x, Rd_entry_d x y F) : S.mem Y M.U := by
  have K := ZFCMinus.models_kp_l M.theory
  have sep : Sep_schema_d M.X := M.separation
  let f : M.X.Domain := ⟨_,m⟩
  obtain ⟨B,b⟩ := entry_bound K f
  obtainₛ V, v := ⟪y ∈ B | ∃ x, Rd_entry_d(x,y,f)⟫ via sep
  suffices Y = V.val from this.symm ▸ V.property
  apply M.z.1.eq_of_same_members
  intro a
  rw [r]
  constructor
  · rintro ⟨x,t⟩
    let p : M.X.Domain := ⟨x,M.edge_key (F := f) t⟩
    let q : M.X.Domain := ⟨a,M.edge_val (F := f) t⟩
    have e := (M.entry p q f).mpr t
    exact (v q).mpr ⟨b _ _ e,p,e⟩
  intro n
  obtain ⟨_,x,e⟩ := (v ⟨_,M.down V.property n⟩).mp n
  exact ⟨_,(M.entry _ _ _).mp e⟩

theorem short_set (h : Short_d S M.U κ)
    (s : SmallSet_d (pairing M.z) κ X) (i : S.MemberSubset X M.U) : S.mem X M.U := by
  by_cases ne : ∃ a, S.mem a X
  · obtain ⟨a,u⟩ := ne
    obtain ⟨α,t,z⟩ := s
    obtain ⟨F,f,c⟩ := pad M.z u (show S.MemberSubset X X from fun _ m => m) z
    have m := h _ t F (sequence f).1 (fun x k y e => i _ ((sequence f).2 x k y e))
    exact M.range_mem m fun y => ⟨fun j => (c y j).imp fun _ b => b.2,
      fun ⟨_,p⟩ => (f.bound_l p).2⟩
  have K := ZFCMinus.models_kp_l M.theory
  obtain ⟨D,d⟩ := KP.difference_exists_d K M.X.nonempty.some M.X.nonempty.some
  suffices X = D.val from this.symm ▸ D.property
  apply M.z.1.eq_of_same_members
  intro y
  exact ⟨fun a => (ne ⟨_,a⟩).elim,fun m => by
    obtain ⟨a,b⟩ := (d ⟨_,M.down D.property m⟩).mp m
    exact (b a).elim⟩

theorem short_relation (h : Short_d S M.U κ) (lt : Inaccessible_d (pairing M.z) κ)
    (x : SmallSet_d (pairing M.z) κ X) (y : SmallSet_d (pairing M.z) κ Y)
    (i : S.MemberSubset X M.U) (j : S.MemberSubset Y M.U)
    (t : ∀ p, S.mem p E → ∃ a, S.mem a X ∧ ∃ b, S.mem b Y ∧ KPair_d S p a b) :
    S.mem E M.U := by
  obtain ⟨P,g⟩ := KP.kprod_exists_l (ZF.modelsKP (ZFC.models_zf_l M.z)) X Y
  have d := SmallSet_d.product M.z lt x y g
  apply M.short_set h (SmallSet_d.subset M.z d (fun p m => (g p).mpr (t _ m)))
  intro p m
  obtain ⟨a,u,b,v,e⟩ := t p m
  exact M.pair_mem (i _ u) (j _ v) e

end TransitiveModel
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
