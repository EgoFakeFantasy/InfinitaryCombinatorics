import MorassTwoCapWidth

/-! # The path of endpoints has rank exactly the height

Use a one-row extension of the endpoint diagram as a reference.
Its top point θ gives the identity path of rank θ. Comparison of
ranks transfers that calculation to the induced diagram. Every
other path is bounded pointwise by this one.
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

theoremₛ Position_d.same_path_rank (base : Base Z ω θ) (d : Diagram_d D θ)
    (e : Diagram_d E θ) (n : NarrowLevels_d D θ θ) (r : NarrowLevels_d E θ θ)
    (h : Position_d D θ p α) (k : Position_d E θ p β) : α = β := by
  have o : OftenLE_d θ p p := by
    intro C c
    obtain ⟨i,it,ic⟩ := (oc_stationary_self_l base.lim).2 _ c
    obtain ⟨_,t⟩ := h.path.get it
    exact ⟨i,ic,_,_,t,t,.inl rfl⟩
  exact (h.le_of_often k base d e r o).antisymm Z (k.ordinal Z) (k.le_of_often h base e d n o)

theoremₛ endpoint_reference (base : Base Z ω θ) :
    ∃ G p, Diagram_d G θ ∧ NarrowLevels_d G θ θ ∧ Position_d G θ p θ ∧
      ∀ i, M.mem i θ → Rd_entry_d i i p := by
  obtain ⟨J,oj,s⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) base.ord
  obtain ⟨G,t⟩ := tip_table Z oj
  have st : TipRows Z G J := ⟨oj,t⟩
  have tj := s.predecessor_mem
  obtain ⟨_,_,c⟩ := st.cell tj
  have m := (st.row tj c).1.predecessor_mem
  obtain ⟨p,a⟩ := Ancestors_d.make st.stage tj (show Pt_d G θ θ from ⟨_,_,c,m⟩)
  have thin : NarrowLevels_d G θ θ := fun _ it _ _ d =>
    below_limit Z base.lim it (st.row (oj.transitive _ tj _ it) d).1
  refine ⟨G,p,(proper_stage st.stage tj).diag,thin,a.position base st.stage tj c m,?_⟩
  intro i it
  obtain ⟨_,d⟩ := tip Z oj (oj.transitive _ tj _ it) tj
  exact a.hit st.stage tj ⟨_,(st.arrow tj).mpr ⟨it,θ,.inr it,.inl rfl,d⟩,d.hit⟩

namespace CapPanel
variable (pan : CapPanel Z D N U V H L θ R E W K)
include pan

theoremₛ endpoint_path (base : Base Z ω θ) :
    ∃ p, Position_d E θ p θ ∧ ∀ i, M.mem i θ → Rd_entry_d i i p := by
  obtain ⟨G,p,d,n,pos,r⟩ := endpoint_reference base
  have hp := pos.path
  have path : Path_d E θ p := by
    refine ⟨hp.1,?_,?_⟩
    · intro i x e
      rw [hp.eq e (r _ (hp.idx e))]
      exact (pan.labels (hp.idx e)).mpr (.inl rfl)
    intro i j x y ij e f
    have jt := hp.idx f
    rw [hp.eq e (r _ (hp.idx e)),hp.eq f (r _ jt)]
    exact pan.endpoints jt ij
  obtain ⟨_,_,_,b⟩ := path_book base pan.diagram path
  obtain ⟨β,v⟩ := (b.listing Z).get path
  have k : Position_d E θ p β := ⟨_,_,_,b,v⟩
  have eq := Position_d.same_path_rank base d pan.diagram n (pan.narrow_rows base.lim) pos k
  exact ⟨p,eq.symm ▸ k,r⟩

theoremₛ spectrum (base : Base Z ω θ) :
    (∃ p, Position_d E θ p β) ↔ Le_d β θ := by
  have n := pan.narrow_rows base.lim
  obtain ⟨_,k,r⟩ := pan.endpoint_path base
  constructor
  · rintro ⟨_,p⟩
    apply p.le_of_often k base pan.diagram pan.diagram n
    intro C c
    obtain ⟨i,it,ic⟩ := (oc_stationary_self_l base.lim).2 _ c
    obtain ⟨_,e⟩ := p.path.get it
    exact ⟨i,ic,_,i,e,r i it,(pan.labels it).mp (p.path.point e)⟩
  rintro (rfl|m)
  · exact ⟨_,k⟩
  obtain ⟨_,t,_⟩ := initial_path base pan.diagram n m
  exact ⟨_,t⟩

end CapPanel

end InfinitaryCombinatorics.Jensen.MorassTwo
