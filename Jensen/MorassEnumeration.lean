import MorassChains
import FineColex

/-! # The ordinal of a well-ordered family of paths

Ranking uses the same internal well-order theorem as the fine-structure
parameters for square. In particular, minimality only quantifies over
sets of the current model.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

structure Line (Z : M.Models ZF) (D h P : M.Domain) : Prop extends Limit Z D h where
  inhabited : ∃ p, M.mem p P
  path : ∀ {p}, M.mem p P → Path_d D h p
  closed : ∀ {p q}, M.mem q P → Path_d D h p → Below_d D p q → M.mem p P
  cmp : ∀ {p q}, M.mem p P → M.mem q P → p = q ∨ Below_d D p q ∨ Below_d D q p
  least : ∀ T, M.MemberSubset T P → (∃ p, M.mem p T) →
    ∃ p, M.mem p T ∧ ∀ q, M.mem q T → UnderPath_d D p q

structure Numbered (Z : M.Models ZF) (D h P T w : M.Domain) : Prop extends Line Z D h P where
  wo : M.IsOrdinal w
  bij : M.IsSetBijectionFromTo (pairs Z) T P w
  order : ∀ {p q x y}, Rd_entry_d p x T → Rd_entry_d q y T → (Below_d D p q ↔ M.mem x y)

theoremₛ Line.rank_subset (ctx : Line Z D h P) (sub : M.MemberSubset A P) :
    ∃ w F, M.IsOrdinal w ∧ M.IsSetBijectionFromTo (pairs Z) F A w ∧
      ∀ q r x y, Rd_entry_d q x F → Rd_entry_d r y F → (Below_d D q r ↔ M.mem x y) := by
  let I := pairs Z
  obtainₛ W, _rel, read := ⟪p, q ∈ A | Below_d(D,p,q)⟫ using I
  have o : Fine.Order W A := by
    constructor
    · intro p mp r
      exact (ctx.path (sub _ mp)).ne ((read _ _).mp r).2.2 Z rfl
    · intro p q t mp mq mt a b
      exact (read _ _).mpr ⟨mp,mt,ctx.trans (ctx.path (sub _ mp)) (ctx.path (sub _ mq))
        (ctx.path (sub _ mt)) ((read _ _).mp a).2.2 ((read _ _).mp b).2.2⟩
    · intro p q mp mq
      rcases ctx.cmp (sub _ mp) (sub _ mq) with e|a|b
      · exact .inl e
      · exact .inr (.inl ((read _ _).mpr ⟨mp,mq,a⟩))
      exact .inr (.inr ((read _ _).mpr ⟨mq,mp,b⟩))
    · intro B ba ne
      obtain ⟨p,mp,s⟩ := ctx.least B (fun x xb => sub _ (ba x xb)) ne
      exact ⟨p,mp,fun q mq => (s _ mq).imp id fun a => (read _ _).mpr ⟨ba _ mp,ba _ mq,a⟩⟩
  obtain ⟨w,T,wo,bij,ord⟩ := o.rank Z
  refine ⟨w,T,wo,bij,?_⟩
  intro p q x y a b
  exact (and_iff_right (bij.1.1.input_mem_of_pairMember b)).symm.trans
    ((and_iff_right (bij.1.1.input_mem_of_pairMember a)).symm.trans
    ((read _ _).symm.trans (ord _ _ _ _ a b)))

theoremₛ Line.enumerate (ctx : Line Z D h P) : ∃ T w, Numbered Z D h P T w := by
  obtain ⟨w,T,wo,bij,ord⟩ := ctx.rank_subset (sub_id _)
  exact ⟨T,w,ctx,wo,bij,fun {_ _ _ _} => ord _ _ _ _⟩

namespace Numbered
variable (ctx : Numbered Z D h P T w)
include ctx

theoremₛ fn : Fn0_d P w T := fn0_of_function_l (ZF.modelsKP Z) ctx.bij.1.1

theoremₛ member (r : Rd_entry_d p x T) : M.mem p P := (ctx.fn.bound_l r).1

theoremₛ level (r : Rd_entry_d p x T) : M.mem x w := (ctx.fn.bound_l r).2

theoremₛ image (mp : M.mem p P) : ∃ x, Rd_entry_d p x T := by
  obtain ⟨_,_,r⟩ := ctx.fn.2.1 _ mp
  exact ⟨_,r⟩

theoremₛ preimage (xw : M.mem x w) : ∃ p, M.mem p P ∧ Rd_entry_d p x T :=
  ctx.bij.2 x xw

theoremₛ eq (r : Rd_entry_d p x T) (s : Rd_entry_d p y T) : x = y :=
  Transitions.value_unique ctx.fn r s

theoremₛ inj (r : Rd_entry_d p x T) (s : Rd_entry_d q x T) : p = q :=
  ctx.bij.1.2 _ _ _ r s

theoremₛ trace (mq : M.mem q P) (ia : Rd_entry_d i a q) (xa : x = a ∨ M.mem x a) :
    ∃ p, M.mem p P ∧ Shadow_d D p q i x := by
  rcases xa with rfl|xa
  · exact ⟨_,mq,self_shadow _ ia⟩
  obtain ⟨p,hp,r⟩ := (ctx.path mq).prefix ctx.toStage ctx.lim ia xa
  exact ⟨p,ctx.closed mq hp r.below,r.shadow⟩

end Numbered

end InfinitaryCombinatorics.Jensen.Morass
