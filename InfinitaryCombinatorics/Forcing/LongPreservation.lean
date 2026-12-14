import InfinitaryCombinatorics.Forcing.LongChain
import InfinitaryCombinatorics.Forcing.LongContinuum
import InfinitaryCombinatorics.Forcing.Preservation

/-! Properness is needed here only in the earlier stages. A name
for a countable enumeration of ω₁ already belongs to one of them. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal

namespace LongLimit

variable {B I : Type} [CompleteBooleanAlgebra B] [LinearOrder I]
  {P : I → Type} [∀ i, Preorder (P i)]
  {e : ∀ i, CompleteLatticeHom (Completion (P i)) B}
  {X : Type}

theorem no_countable_enum (h : LongLimit e) (reg : (Order.cof I).IsRegular)
    (proper : ∀ i, ProperOnClub (P i))
    (v : ℕ → X → B) (hv : PartitionName v) (big : ℵ₀ < #X) :
    (⨅ x, ⨆ n, v n x) = ⊥ := by
  rcases lt_or_ge #X (Order.cof I) with lt | ge
  · obtain ⟨i,hi⟩ := h.collect lt (fun x n => v n x)
    choose w hw using fun n x => hi x n
    have valid : PartitionName w := by
      refine ⟨fun n => h.injective i ?_,fun n x y ne => h.injective i ?_⟩
      · simp only [map_iSup,hw,map_top,hv.1]
      rw [map_inf,hw,hw,map_bot,hv.2 n x y ne]
    have eq := congrArg (e i) ((proper i).no_collapse valid big)
    simpa only [map_iInf,map_iSup,hw,map_bot] using eq
  exact h.cc.noCollapse reg ge (mk_nat.trans_lt big) hv

end LongLimit
end InfinitaryCombinatorics.Forcing
