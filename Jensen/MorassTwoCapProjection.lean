import MorassTwoCapTable

/-! # Projection and closure of the lifted table

Projection forgets exactly the endpoint parameter. Every ordinary map
has a lift with the full endpoint. Composition computes a lift in
the same table, so there is no compatibility condition on choices of codes.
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

namespace CapRows
variable (ctx : CapRows Z D N U V H W K)
include ctx

theoremₛ old (jh : M.mem j H) (cj : Cell_d U j b B) : ∃ C, Cell_d V j b C :=
  (ctx.table.2 _ jh _ _ cj).1

theoremₛ cell (jh : M.mem j H) (cj : Cell_d V j b B) : ∃ C, Cell_d U j b C := by
  obtain ⟨_,_,c⟩ := ctx.table.1.cell jh
  obtain ⟨_,d⟩ := ctx.old jh c
  obtain ⟨rfl,_⟩ := ctx.st.diag.1.eq jh cj d
  exact ⟨_,c⟩

theoremₛ leg (jh : M.mem j H) (cj : Cell_d V j b B) :
    Leg_d U i j m ↔ CapLeg_d V W K i j b m := by
  constructor
  · rintro ⟨_,_,_,c,p⟩
    obtain ⟨_,d⟩ := ctx.old jh c
    obtain ⟨rfl,_⟩ := ctx.st.diag.1.eq jh cj d
    exact ((ctx.table.2 _ jh _ _ c).2.2 _ _).mp p
  intro p
  obtain ⟨_,c⟩ := ctx.cell jh cj
  refine ⟨?_,_,_,c,((ctx.table.2 _ jh _ _ c).2.2 _ _).mpr p⟩
  obtain ⟨_,_,_,_,_,_,l,_⟩ := p
  exact l.1

theoremₛ read (jh : M.mem j H) (ci : Cell_d V i a A) (cj : Cell_d V j b B)
    (l : Leg_d U i j m) : ∃ f t, Map_d V i j f ∧ Capped Z D N a b f t m := by
  have ih := ctx.st.down jh l.1
  obtain ⟨_,_,_,_,_,c,p,q,r⟩ := (ctx.leg jh cj).mp l
  obtain ⟨rfl,_⟩ := ctx.st.diag.1.eq ih ci c
  exact ⟨_,_,p,r.capped ctx.rows ctx.pool (ctx.bound _ ih _ _ ci) (ctx.bound _ jh _ _ cj) q⟩

theoremₛ put (jh : M.mem j H) (ci : Cell_d V i a A) (cj : Cell_d V j b B)
    (p : Map_d V i j f) (q : Cap_d a b f t) : ∃ m, Leg_d U i j m ∧ Capped Z D N a b f t m := by
  obtain ⟨_,mk,r⟩ := ctx.pool.cap_code Z a b f t
  exact ⟨_,(ctx.leg jh cj).mpr ⟨mk,_,_,_,_,ci,p,q,r⟩,r.capped ctx.rows ctx.pool
    (ctx.bound _ (ctx.st.down jh p.1) _ _ ci) (ctx.bound _ jh _ _ cj) q⟩

theoremₛ put_full (jh : M.mem j H) (ci : Cell_d V i a A) (cj : Cell_d V j b B)
    (p : Map_d V i j f) : ∃ m, Leg_d U i j m ∧ Capped Z D N a b f b m :=
  ctx.put jh ci cj p (full_cap (ctx.st.arrow jh ci cj p))

theoremₛ projection : Projects_d U V H := by
  refine ⟨ctx.st.diag.1,fun _ jh _ _ => ctx.old jh,?_⟩
  intro j jh i ij a A b B ci cj f
  obtain ⟨_,u⟩ := ctx.old (ctx.st.down jh ij) ci
  obtain ⟨_,v⟩ := ctx.old jh cj
  constructor
  · intro p
    obtain ⟨_,l,q⟩ := ctx.put_full jh u v p
    exact ⟨_,l,q.level_map⟩
  rintro ⟨_,l,q⟩
  obtain ⟨_,_,p,r⟩ := ctx.read jh u v l
  exact r.level_map.unique Z r.embedding q ▸ p

theoremₛ maps (jh : M.mem j H) (ci : Cell_d V i a A) (cj : Cell_d V j b B)
    (l : Leg_d U i j m) : Embedding_d D a b m := by
  obtain ⟨_,_,_,e⟩ := ctx.read jh ci cj l
  exact e.embedding

theoremₛ compose (kh : M.mem k H) (ci : Cell_d V i a A)
    (l : Leg_d U i j m) (r : Leg_d U j k n) :
    ∃ o, Leg_d U i k o ∧ Vertical_d D a m n o := by
  have jh := ctx.st.down kh r.1
  obtain ⟨_,_,cj⟩ := ctx.st.cell jh
  obtain ⟨_,_,ck⟩ := ctx.st.cell kh
  obtain ⟨_,_,p,d⟩ := ctx.read jh ci cj l
  obtain ⟨_,_,q,e⟩ := ctx.read kh cj ck r
  obtain ⟨_,h,mul⟩ := ctx.st.compose kh p q
  obtain ⟨_,s⟩ := e.cap.get d.cap.2.1
  obtain ⟨_,t,v⟩ := ctx.put kh ci ck h
    (d.cap.product Z e.oa e.cap (ctx.st.arrow kh ci ck h) mul s)
  exact ⟨_,t,d.vertical e v mul s⟩

end CapRows

end InfinitaryCombinatorics.Jensen.MorassTwo
