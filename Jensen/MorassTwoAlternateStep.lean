import MorassTwoAlternate

/-! # Enclosing a copy of the source in each omitted interval

At a limit a witness already appears in an earlier factor. At a
successor either the gap was present before the last step or one
can replace the moving leg by the fixed leg.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

theoremₛ alternative_step (st : Stage Z D N) (jn : M.mem j N)
    (ih : ∀ k, M.mem k j → Alternatives_d D k) : Alternatives_d D j := by
  intro i f x m gap
  have via {k p q} (d : Map_d D i k p) (e : Map_d D k j q)
      (pr : Product_d p q f) (a : ArrowGap_d p x) :
      ∃ g, Map_d D i j g ∧ Alternate_d f g x := by
    obtain ⟨_,v,h⟩ := ih _ e.1 _ _ _ d a
    obtain ⟨_,b,l⟩ := st.compose jn v e
    exact ⟨_,b,h.post st jn d v e m b pr l⟩
  rcases limit_or_next Z (st.ord.mem jn) m.1 with lim|⟨k,s⟩
  · obtain ⟨_,ik,kj,h⟩ := gap.earlier st jn lim m
    obtain ⟨_,_,d,e,pr⟩ := st.factor jn ik kj m
    exact via d e pr (h _ _ d e pr)
  rcases pred_cases Z s m.1 with rfl|ik
  · exact gap.opposite st jn s m
  have kj := s.predecessor_mem
  have kn := st.down jn kj
  obtain ⟨_,_,ci⟩ := st.cell (st.down jn m.1)
  obtain ⟨_,_,ck⟩ := st.cell kn
  obtain ⟨_,_,cj⟩ := st.cell jn
  obtain ⟨_,_,d,e,pr⟩ := st.factor jn ik kj m
  obtain ⟨_,xy,_⟩ := id gap
  obtain ⟨_,xz,zy⟩ := st.mid jn d e m pr xy
  rcases gap.factors Z (st.arrow kn ci ck d) (st.arrow jn ck cj e)
      (st.arrow jn ci cj m) (st.row jn cj).1 pr xz with a|b
  · exact via d e pr a
  obtain ⟨_,v,t,w,h,l⟩ := b.opposite st jn s e
  obtain ⟨_,u,r⟩ := st.compose jn d v
  refine ⟨_,u,t,pr _ _ _ xz w,?_,?_⟩
  · intro a ax b ab
    obtain ⟨_,ac,cb⟩ := st.mid jn d e m pr ab
    exact r _ _ _ ac (h _ ((st.strict kn d ac xz).mp ax) _ cb)
  intro a b ab
  obtain ⟨_,_,cb⟩ := st.mid jn d v u r ab
  exact l _ _ cb

theoremₛ alternatives (st : Stage Z D N) (jn : M.mem j N) : Alternatives_d D j := by
  obtainₛ B, read := ⟪k ∈ N | ¬ Alternatives_d(D,k)⟫
  apply Classical.byContradiction
  intro bad
  obtain ⟨k,b,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨_,(read _).mpr ⟨jn,bad⟩⟩
  obtain ⟨kn,no⟩ := (read _).mp b
  exact no (alternative_step st kn fun l lk => Classical.byContradiction fun h =>
    min _ ((read _).mpr ⟨st.down kn lk,h⟩) lk)

end InfinitaryCombinatorics.Jensen.MorassTwo
