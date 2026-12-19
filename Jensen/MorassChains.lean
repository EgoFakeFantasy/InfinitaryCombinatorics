import MorassBranch

/-! # Closed initial segments of the tree of paths

A path need only enter a given segment at one row. All its later
coordinates then follow each map carrying the endpoint.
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

theoremₛ Shadow_d.le (r : Shadow_d D p q i x) (hq : Path_d D h q)
    (ia : Rd_entry_d i a q) : x = a ∨ M.mem x a := by
  obtain ⟨_,s|⟨rfl,e⟩⟩ := r
  · exact .inr (hq.eq s.2.1 ia ▸ s.lt)
  exact .inl (hq.eq e ia)

theoremₛ Shadow_d.later (r : Shadow_d D p q i x) (ctx : Stage Z D h)
    (hp : Path_d D h p) (hq : Path_d D h q) (ij : M.mem i j)
    (jy : Rd_entry_d j y p) : Shadow_d D p q j y := by
  obtain ⟨_,s|⟨rfl,_⟩⟩ := r
  · obtain ⟨_,jb⟩ := hq.get (hp.idx jy)
    exact (s.later ctx hp hq ij jy jb).shadow
  exact self_shadow _ jy

theoremₛ Shadow_d.lift (r : Shadow_d D p q i x) (ctx : Stage Z D h)
    (hq : Path_d D h q) (ia : Rd_entry_d i a q) (jy : Rd_entry_d j y p)
    (jb : Rd_entry_d j b q) (m : Map_d D i j f) (ab : Rd_entry_d a b f) :
    Rd_entry_d x y f := by
  obtain ⟨_,s|⟨rfl,e⟩⟩ := r
  · obtain rfl := hq.eq ia s.2.1
    exact s.lift ctx (hq.idx jb) m.1 jy jb m ab
  obtain rfl := hq.eq e ia
  exact hq.eq jb jy ▸ ab

theoremₛ Shadow_d.chain (r : Shadow_d D p q i x) (s : Shadow_d D q t i y)
    (ctx : Stage Z D h) (hq : Path_d D h q) (ht : Path_d D h t) :
    Shadow_d D p t i x := by
  obtain ⟨_,a|⟨rfl,e⟩⟩ := r
  · obtain ⟨_,b|⟨rfl,_⟩⟩ := s
    · obtain rfl := hq.eq a.2.1 b.1
      exact (a.chain b ctx hq ht).shadow
    exact a.shadow
  exact hq.eq s.entry e ▸ s

theoremₛ UnderPath_d.eventual (r : UnderPath_d D p q) (ctx : Limit Z D h)
    (hp : Path_d D h p) (hq : Path_d D h q) :
    ∃ i, M.mem i h ∧ ∀ j y, M.mem i j → Rd_entry_d j y p → Shadow_d D p q j y := by
  rcases r with rfl|⟨i,x,_,s⟩
  · obtain ⟨i,ih⟩ := ctx.lim.2.1
    exact ⟨i,ih,fun _ _ _ a => self_shadow _ a⟩
  exact ⟨i,hp.idx s.1,fun _ _ ij jy => s.shadow.later ctx.toStage hp hq ij jy⟩

theoremₛ UnderPath_d.trans (a : UnderPath_d D p q) (b : UnderPath_d D q r)
    (ctx : Limit Z D h) (hp : Path_d D h p) (hq : Path_d D h q) (hr : Path_d D h r) :
    UnderPath_d D p r := by
  rcases a with rfl|a
  · exact b
  rcases b with rfl|b
  · exact .inr a
  exact .inr (ctx.trans hp hq hr a b)

end InfinitaryCombinatorics.Jensen.Morass
