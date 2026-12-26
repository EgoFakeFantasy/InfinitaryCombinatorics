import StrongGuessTrimGraph

/-! # Moving isolated points

A point can move only within its original gap. Retained limit
points stay fixed. Consequently the new set has exactly the
same accumulation points and its order is the original order
on the retained set.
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


structure Shift (Z : M.Models ZF) (z C D f V : M.Domain) : Prop where
  ord : M.IsOrdinal z
  club : Oc_club_d z D
  sub : M.MemberSubset D C
  fn : M.IsSetFunctionFromTo (pairs Z) f D z
  ran : M.IsRangeOf (pairs Z) V f
  lower : ∀ {x u}, Rd_entry_d x u f → x = u ∨ M.mem x u
  upper : ∀ {x u y}, Rd_entry_d x u f → M.mem y C → M.mem x y → M.mem u y
  fixed : ∀ {x u}, Rd_entry_d x u f → Oc_acc_d D x → x = u

namespace Shift

theoremₛ arg (h : Shift Z z C D f V) (e : Rd_entry_d x u f) : M.mem x D :=
  h.fn.input_mem_of_pairMember e

theoremₛ val (h : Shift Z z C D f V) (e : Rd_entry_d x u f) : M.mem u V :=
  (h.ran _).mpr ⟨_,e⟩

theoremₛ limit (h : Shift Z z C D f V) (e : Rd_entry_d x u f) : M.mem u z :=
  h.fn.output_mem_of_pairMember e

theoremₛ left (h : Shift Z z C D f V) (e : Rd_entry_d x u f) (l : M.mem w x) :
    M.mem w u := (h.lower e).elim (fun k => k ▸ l)
      (fun m => (h.ord.mem (h.limit e)).transitive _ m _ l)

theoremₛ right (h : Shift Z z C D f V) (e : Rd_entry_d x u f)
    (o : M.IsOrdinal y) (l : M.mem u y) : M.mem x y :=
  (h.lower e).elim (fun k => k.symm ▸ l) (fun m => o.transitive _ l _ m)

theoremₛ strict (h : Shift Z z C D f V) (e : Rd_entry_d x u f)
    (g : Rd_entry_d y v f) (l : M.mem x y) : M.mem u v :=
  h.left g (h.upper e (h.sub _ (h.arg g)) l)

theoremₛ source_lt (h : Shift Z z C D f V) (e : Rd_entry_d x u f)
    (g : Rd_entry_d y v f) (l : M.mem u v) : M.mem x y := by
  let K := ZF.modelsKP Z
  rcases KP.ordinal_trichotomy_l K (h.ord.mem (h.club.1.1 _ (h.arg e)))
      (h.ord.mem (h.club.1.1 _ (h.arg g))) with k|t|t
  · subst y
    exact (KP.mem_irrefl_d K _ (h.fn.1.2 _ _ _ e g ▸ l)).elim
  · exact t
  exact (KP.mem_irrefl_d K v ((h.ord.mem (h.limit g)).transitive _ l _ (h.strict g e t))).elim

theoremₛ injective (h : Shift Z z C D f V) (e : Rd_entry_d x u f)
    (g : Rd_entry_d y u f) : x = y := by
  let K := ZF.modelsKP Z
  rcases KP.ordinal_trichotomy_l K (h.ord.mem (h.club.1.1 _ (h.arg e)))
      (h.ord.mem (h.club.1.1 _ (h.arg g))) with k|t|t
  · exact k
  · exact (KP.mem_irrefl_d K u (h.strict e g t)).elim
  exact (KP.mem_irrefl_d K u (h.strict g e t)).elim

theoremₛ old_acc (h : Shift Z z C D f V) (o : M.IsOrdinal y) (p : Oc_acc_d V y) :
    Oc_acc_d D y := by
  have un (t) (m : M.mem t y) : ∃ x, M.mem x y ∧ M.mem t x ∧ M.mem x D := by
    obtain ⟨u,k,l,a⟩ := p.2 _ m
    obtain ⟨v,n,w,b⟩ := p.2 _ k
    obtain ⟨s,e⟩ := (h.ran _).mp a
    obtain ⟨x,g⟩ := (h.ran _).mp b
    have ux := h.upper e (h.sub _ (h.arg g)) (h.source_lt e g w)
    exact ⟨x,h.right g o n,(h.ord.mem (h.club.1.1 _ (h.arg g))).transitive _ ux _ l,h.arg g⟩
  obtain ⟨t,m,_⟩ := p.1
  obtain ⟨x,k,_,n⟩ := un t m
  exact ⟨⟨x,k,n⟩,un⟩

theoremₛ new_club (h : Shift Z z C D f V) : Oc_club_d z V := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro u m
    obtain ⟨_,e⟩ := (h.ran _).mp m
    exact h.limit e
  · intro y m a
    have b := h.old_acc (h.ord.mem m) a
    obtain ⟨u,_,e⟩ := h.fn.2.2 _ (h.club.1.2 _ m b)
    exact (h.fixed e b).symm ▸ h.val e
  intro t m
  obtain ⟨x,k,l⟩ := h.club.2 _ m
  obtain ⟨u,_,e⟩ := h.fn.2.2 _ k
  exact ⟨u,h.val e,h.left e l⟩

theoremₛ source_step (h : Shift Z z C D f V) (e : Rd_entry_d x u f)
    (g : Rd_entry_d y v f) (s : Step_d V u v) : Step_d D x y := by
  refine ⟨h.arg e,h.arg g,h.source_lt e g s.2.2.1,?_⟩
  intro t k l m
  obtain ⟨w,_,a⟩ := h.fn.2.2 _ k
  exact s.2.2.2 w (h.val a) (h.strict e a l) (h.strict a g m)

end Shift

end InfinitaryCombinatorics.Jensen.StrongGuessing
