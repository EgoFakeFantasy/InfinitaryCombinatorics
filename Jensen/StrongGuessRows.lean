import StrongGuessWitness

/-! # Internal row graphs and coherent parameters

Use the exact domain S of nonzero limits. A graph attached to
the rows may have a different codomain. All entries use the
same ordered-pair convention as the square graph.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.StrongGuessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Square
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν ρ a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


structure Table (S F : M.Domain) : Prop where
  get : ∀ z, M.mem z S → ∃ y, Rd_entry_d z y F
  key : ∀ {z y}, Rd_entry_d z y F → M.mem z S
  unique : ∀ {z x y}, Rd_entry_d z x F → Rd_entry_d z y F → x = y

theoremₛ table_of_function (Z : M.Models ZF) (f : M.IsSetFunctionFromTo (pairs Z) F S P) : Table S F :=
  ⟨fun z => (f.2.1 z).mp,fun e => f.input_mem_of_pairMember e,fun e k => f.1.2 _ _ _ e k⟩

structure Rows (Z : M.Models ZF) (κ θ S F : M.Domain) : Prop extends Table S F where
  height : M.IsOrdinal θ
  index : M.IsOrdinal κ
  limits : Limits θ S
  function : M.IsSetFunction (pairs Z) F
  club : ∀ {z C}, Rd_entry_d z C F → Oc_club_d z C
  short : ∀ {z C}, Rd_entry_d z C F → Short κ C
  trace : ∀ {z C y B}, Rd_entry_d z C F → M.mem y z → Oc_acc_d C y →
    Rd_entry_d y B F → Trace C y B

namespace Rows

theoremₛ at_limit (c : Rows Z κ θ S F) (m : M.mem z S) : M.IsLimitOrdinal z :=
  (limit_iff c.height ((c.limits _).mp m).1).mp ((c.limits _).mp m)

theoremₛ bound (c : Rows Z κ θ S F) (e : Rd_entry_d z C F) : M.mem z θ := ((c.limits _).mp (c.key e)).1

theoremₛ lim (c : Rows Z κ θ S F) (e : Rd_entry_d z C F) : M.IsLimitOrdinal z := c.at_limit (c.key e)

theoremₛ ord (c : Rows Z κ θ S F) (e : Rd_entry_d z C F) : M.IsOrdinal z := (c.lim e).1

theoremₛ below (c : Rows Z κ θ S F) (e : Rd_entry_d z C F) (m : M.mem y z) (a : Oc_acc_d C y) :
    M.mem y S := by
  have yt := c.height.transitive _ (c.bound e) _ m
  exact (c.limits _).mpr ((limit_iff c.height yt).mpr (a.limit_l ((c.ord e).mem m)))

theoremₛ rank (c : Rows Z κ θ S F) (e : Rd_entry_d z C F) :
    ∃ τ r, M.MemberSubset τ κ ∧ Or_subset_rank_d (pairs Z) C τ r :=
  (short_iff_rank Z c.index (c.ord e) (c.club e).1.1).mp (c.short e)

theoremₛ ranked (c : Rows Z κ θ S F) : Oc_card_square_d (pairs Z) κ θ F := by
  refine ⟨c.function,fun z m l => c.get z ((c.limits _).mpr ((limit_iff c.height m).mpr l)),
    fun _ _ e => ⟨c.club e,c.rank e⟩,?_⟩
  intro z _ C e y m a
  obtain ⟨B,g⟩ := c.get y (c.below e m a)
  exact ⟨B,g,c.trace e m a g⟩

end Rows

theoremₛ rows_of_ranked (Z : M.Models ZF) (ko : M.IsOrdinal κ) (o : M.IsOrdinal θ)
    (f : Oc_card_square_d (pairs Z) κ θ F) : ∃ S G, Rows Z κ θ S G := by
  obtain ⟨S,s⟩ := limits Z θ o
  obtain ⟨G,⟨_,_,fn,h⟩,_⟩ := from_ranked Z o f s
  have p := fn0_function_l (ZF.modelsKP Z) fn
  exact ⟨S,G,⟨table_of_function Z p,o,ko,s,p.1,fun e => club_iff.mp (h _ _ e).1,
    fun e => (h _ _ e).2.1,fun e m a g =>
      ((h _ _ e).2.2 _ ((acc_iff m).mpr a)).2 _ g⟩⟩

structure Stable (S F H : M.Domain) : Prop extends Table S H where
  same : ∀ {z C y u v}, Rd_entry_d z C F → M.mem y z → Oc_acc_d C y →
    Rd_entry_d z u H → Rd_entry_d y v H → v = u

structure Marks (S F H : M.Domain) : Prop extends Table S H where
  sub : ∀ {z C A}, Rd_entry_d z C F → Rd_entry_d z A H → M.MemberSubset A C
  trace : ∀ {z C y A B}, Rd_entry_d z C F → M.mem y z → Oc_acc_d C y →
    Rd_entry_d z A H → Rd_entry_d y B H → Trace A y B

end InfinitaryCombinatorics.Jensen.StrongGuessing
