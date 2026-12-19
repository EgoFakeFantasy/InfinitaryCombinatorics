import MorassBranches

/-! # The lower tests depend only on the indicated carrier

For the reduction certificate we use condensation. Its transitive
target must be this carrier or a member of it.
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

theoremₛ Sample_d.localize (a : Sample_d (pairs Z) ω κ U W s Y r q)
    (st : Stock_d (pairs Z) ω U s)
    (sub : ∀ z, M.mem z U → M.mem z Y → M.mem z X) :
    Sample_d (pairs Z) ω κ U W s X r q := by
  obtain ⟨⟨e,es,⟨p,n,b,py⟩,v⟩,fq,qu,qy,kq⟩ := a
  have pu := (st.read es b).1
  exact ⟨⟨e,es,⟨p,n,b,fun z m => sub _ (pu z m) (py z m)⟩,v⟩,fq,qu,
    fun z m => sub _ (qu z m) (qy z m),kq⟩

theoremₛ VisibleReduction_d.localize (a : VisibleReduction_d X H I)
    (arc : Archive Z ω T A) (l : Level_d A U L B W E)
    (seg : Seg_d W E r) (h : Hull_d U B r κ q q H)
    (same : ∀ z, M.mem z U → (M.mem z X ↔ M.mem z Y))
    (top : M.mem U X → M.mem U Y) :
    VisibleReduction_d Y H I := by
  have cl := h.2.1.2.2.2
  obtain ⟨V,_,_,_,_,_,j,g,vu,_,red⟩ := arc.hierarchy.collapse l seg h.1 cl.1 cl.2
  have tv := (arc.good g).tr
  obtain ⟨vx,hit⟩ := (visible_reduction_iff Z red.sy.iso tv).mp a
  have vy : M.mem V Y := vu.elim (fun e => e.symm ▸ top (e ▸ vx)) (fun m => (same _ m).mp vx)
  have sub : M.MemberSubset V U := by
    rcases vu with rfl|m
    · exact sub_id _
    exact (arc.good l).tr _ m
  exact (visible_reduction_iff Z red.sy.iso tv).mpr
    ⟨vy,fun _ y e => (hit _ y e).trans (same _ (sub _ (red.sy.iso.function.bound_l e).2))⟩

theoremₛ LowerTests_d.localize (big : LowerTests_d (pairs Z) ω κ U B W E X i)
    (arc : Archive Z ω T A) (l : Level_d A U L B W E)
    (same : ∀ z, M.mem z U → (M.mem z X ↔ M.mem z Y))
    (top : M.mem U X → M.mem U Y) :
    LowerTests_d (pairs Z) ω κ U B W E Y i := by
  have src := arc.good l
  constructor
  · intro r seg q fq qu qy H I h k z zh zy
    exact big.1 r seg q fq qu (fun _ m => (same _ (qu _ m)).mpr (qy _ m))
      H I h k z zh ((same _ (h.1 _ zh)).mpr zy)
  intro r q a H I h k
  have test := big.2 r q (a.localize src.top (fun _ m => (same _ m).mpr)) H I h k
  refine ⟨test.1.localize arc l (a.1.earlier src.ord).1 h same top,?_⟩
  intro b bu by' z zb zy
  exact test.2 b bu ((same _ bu).mpr by') z zb ((same _ (src.tr _ bu _ zb)).mpr zy)

end InfinitaryCombinatorics.Jensen.Morass
