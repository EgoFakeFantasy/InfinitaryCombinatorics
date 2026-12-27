import MorassTwoGrowingMap

/-! # Composing comparisons in increasing request order

The first still pending input strictly increases. Hence the next
map fixes the whole prefix fixed by the first one. Straightness
above later requests is preserved by composition.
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

theoremₛ GrowingMap.compose (h : GrowingMap D i X a b s t f)
    (k : GrowingMap D i X b c t r g) (st : Stage Z D N) (cn : M.mem c N)
    (labels : EntranceLabels_d D i X) (more : ∃ x, Pending_d X t x)
    (m : Map_d D a c l) (pr : Product_d f g l) : GrowingMap D i X a c s r l := by
  have bn := st.down cn k.leg.1
  have an' := st.down bn h.leg.1
  have in' := st.down an' h.src.1
  obtain ⟨_,_,ci⟩ := st.cell in'
  obtain ⟨_,_,ca⟩ := st.cell an'
  obtain ⟨_,_,cb⟩ := st.cell bn
  obtain ⟨_,_,cc⟩ := st.cell cn
  have af := st.arrow bn ca cb h.leg
  have ag := st.arrow cn cb cc k.leg
  have al := st.arrow cn ca cc m
  refine ⟨h.src,k.dst,m,h.mul.right_assoc k.mul pr af.fn ag.fn al.fn,
    h.gain.then_gain k.gain.1,?_,?_,?_⟩
  · obtain ⟨z,pt,bd⟩ := k.bounded
    refine ⟨z,pt,?_⟩
    intro x y xy
    obtain ⟨_,_,hy⟩ := st.mid cn h.leg k.leg m pr xy
    exact bd _ _ hy
  · intro q p first qp x xp
    obtain ⟨u,next⟩ := next_gap Z more
    have qu := h.gain.strict first next.1 Z (st.row in' ci).1
      (st.point in' ci (labels _ first.1.1)) (st.point in' ci (labels _ next.1.1))
    obtain ⟨_,uv⟩ := st.get bn k.src (labels _ next.1.1)
    obtain ⟨_,py⟩ := st.get bn h.leg (st.bounds an' h.src qp).2
    have fix := h.fixed first qp _ xp
    have xy := (af.strict fix py).mp xp
    have yv := (st.strict bn h.dst (h.mul _ _ _ qp py) uv).mp qu
    exact pr _ _ _ fix (k.fixed next uv _
      (((st.row bn cb).1.mem (st.point bn cb (st.bounds bn k.src uv).2)).transitive _ yv _ xy))
  intro x y p xy
  obtain ⟨_,xz,zy⟩ := st.mid cn k.src k.leg k.dst k.mul xy
  exact (h.clear (k.gain.back p) xz).comp (k.clear p xy) af.fn ag al.fn pr zy

theoremₛ GrowingMap.product (h : GrowingMap D i X a b s t f)
    (k : GrowingMap D i X b c t r g) (v : GrowingMap D i X a c s r l)
    (st : Stage Z D N) (cn : M.mem c N) (labels : EntranceLabels_d D i X)
    (more : ∃ x, Pending_d X r x) : Product_d f g l := by
  obtain ⟨_,m,pr⟩ := st.compose cn h.leg k.leg
  have prev : ∃ x, Pending_d X t x := by
    obtain ⟨_,a⟩ := more
    exact ⟨_,k.gain.back a⟩
  obtain rfl := (h.compose k st cn labels prev m pr).unique st cn labels more v
  exact pr

end InfinitaryCombinatorics.Jensen.MorassTwo
