import StrongGuessSingularPiece
import StrongGuessCofinalChoices
import StrongGuessRegular

/-! # A partition at every uncountable predecessor

The singular construction composes the stable stamp with an
internal choice of one request per occupied stamp. The resulting
label is the requested length itself, in the same form as at a
regular predecessor.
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


theoremₛ singular_split (ctx : Context Z ω κ θ) (rows : Rows Z κ θ S F)
    (n : ¬ M.IsRegularCardinal (pairs Z) κ) : ∃ G H, Split Z κ θ S G H := by
  obtain ⟨μ,P,f,mk,p⟩ := ctx.sparse n
  obtain ⟨J,m⟩ := mark_ranks rows P
  obtain ⟨K,cut,r⟩ := trim_graph rows m.toMarks
  obtain ⟨L,st⟩ := stamps ctx rows p m cut
  obtain ⟨g,fn,v⟩ := choose_pieces ctx p (fun _ k => singular_piece ctx rows p mk m cut r st k)
  obtain ⟨h,u,a⟩ := assignment ctx p fn
  obtain ⟨H,t,read⟩ := stable_composition Z st.toStable st.bound u
  have bound {z i} (e : Rd_entry_d z i H) : M.mem i κ := by
    obtain ⟨_,l⟩ := st.get _ (t.key e)
    obtain ⟨_,b,w⟩ := u.2.2 _ (st.bound l)
    exact t.unique (read _ _ _ l w) e ▸ b
  have ready (d) (k : M.mem d κ) :
      ∃ δ, M.mem δ κ ∧ M.MemberSubset d δ ∧ Reservoir_d (pairs Z) κ θ K H δ := by
    obtain ⟨i,δ,j,e,b,w,l⟩ := p.cofinal_choices fn (fun i δ j m n => (v i δ j m n).1) u a k
    have dk := p.fn.output_mem_of_pairMember e
    refine ⟨δ,dk,(ctx.kc.1.mem dk).transitive _ l,?_⟩
    intro E c
    obtain ⟨z,C,A,s,y⟩ := (v i δ j e b).2 E c
    exact ⟨z,C,A,read _ _ _ s w,y⟩
  obtain ⟨G,s⟩ := split_of_reservoirs ctx r t bound ready
  exact ⟨G,H,s⟩

theoremₛ split_square (ctx : Context Z ω κ θ)
    (sq : Oc_card_square_d (pairs Z) κ θ F) : ∃ S G H, Split Z κ θ S G H := by
  obtain ⟨S,_,rows⟩ := rows_of_ranked Z ctx.kc.1 ctx.ht.1 sq
  refine ⟨S,?_⟩
  by_cases reg : M.IsRegularCardinal (pairs Z) κ
  · exact regular_split ctx rows reg
  exact singular_split ctx rows reg

end InfinitaryCombinatorics.Jensen.StrongGuessing
