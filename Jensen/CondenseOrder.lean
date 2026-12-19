import CondenseNames

/-! # New ordinals and the order on the span

The only possible new ordinal is the old height. Its name is
absolute, as is the least name of each value in the span. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q o G H J K O S γ δ η ξ i' x' y' k' a' b' c' d' p' q' r' s' t' z' w' m' v' G' : M.Domain}
open YesMetaZFC.SetTheory.Internal

variable {Z : M.Models ZF} {D₀ : Nat}

namespace Extension
variable (h : Extension Z ω U L X V N j P Q Y)
include h

theoremₛ height (u : Height_d U γ) (v : Height_d V δ) : Sends_d U V j γ δ := by
  obtain ⟨i,t⟩ := num_exists_l (ZF.modelsKP Z) 2
  obtain ⟨k,e⟩ := h.map (h.nat _ (num_mem_l Z.1 h.hw t))
  exact ⟨i,i,i,k,k,k,e,e,e,draw_height Z u t,draw_height Z v ((h.num e _).mp t)⟩

theoremₛ ordinal (u : Stage_d ω γ U) (v : Stage_d ω δ V)
    (e : Sends_d U V j w w') (o : M.IsOrdinal w') : M.IsOrdinal w := by
  rcases h.target.only Z v (h.trace e).2 o with eq|wv
  · exact ((h.same e (h.height u.2.2.2 v.2.2.2)).mpr eq).symm ▸ u.1
  exact h.pull _ _ (h.right e wv) o

theoremₛ names (e : Sends_d U V j w w') : ∃ i x y i' x' y',
    Rd_entry_d i i' j ∧ Rd_entry_d x x' j ∧ Rd_entry_d y y' j ∧
    Low_d U L w i x y ∧ Low_d V N w' i' x' y' := by
  have wy := (h.trace e).1
  obtain ⟨i,x,y,d⟩ := low_ex Z h.well h.source (h.span.sub h.source h.sub _ wy)
  obtain ⟨ix,xx,yx⟩ := h.span.coords h.access wy d
  obtain ⟨i',a⟩ := h.map ix
  obtain ⟨x',b⟩ := h.map xx
  obtain ⟨y',c⟩ := h.map yx
  obtain ⟨v,t⟩ := draw_ex Z V i' x' y'
  have k : Sends_d U V j w v := ⟨_,_,_,_,_,_,a,b,c,d.1.2.2.2,t⟩
  obtain rfl := (h.same e k).mp rfl
  exact ⟨_,_,_,_,_,_,a,b,c,d,h.low h.access (by decide) a b c d t⟩

theoremₛ compare (l : Sorted_d U L P R) (r : Sorted_d V N Q S)
    (e : Sends_d U V j w w') (f : Sends_d U V j v v') :
    Rd_entry_d w v R ↔ Rd_entry_d w' v' S := by
  obtain ⟨_,_,_,_,_,_,i,x,y,d,t⟩ := h.names e
  obtain ⟨_,_,_,_,_,_,k,a,b,g,u⟩ := h.names f
  exact (l.test h.well h.source d g).trans
    ((h.lex i x y k a b).trans (r.test h.dst h.target t u).symm)

end Extension

/-- A full schedule on the trace transfers closure of all its subsets. -/
theoremₛ Chart.prepared (h : Chart Z ω U L X V N j)
    (pre : Prepared_d U L X ω) (cp : Copies_d j p q) :
    Prepared_d U L p ω ↔ Prepared_d V N q ω := by
  obtain ⟨E,a⟩ := agenda_ex Z ω U L
  obtain ⟨F,b⟩ := agenda_ex Z ω V N
  obtain ⟨W,w⟩ := priority_ex Z L E
  obtain ⟨R,r⟩ := priority_ex Z N F
  have g : Route Z ω U L X V N j E W F R := ⟨h,a,b,w,r⟩
  have m := g.full ((a.closed h.hw h.well h.sub).mpr pre)
  exact (a.closed h.hw h.well (sub_comp (cp.left h.iso) h.sub)).symm.trans
    ((m.shut h.iso cp).trans (b.closed h.hw h.dst (cp.right h.iso)))

end InfinitaryCombinatorics.Jensen.Fine
