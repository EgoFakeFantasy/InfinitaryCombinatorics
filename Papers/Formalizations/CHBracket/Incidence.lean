import Formalizations.CHBracket.SquareEdge
import Formalizations.CHBracket.Tests

/-!
# A closed family of graphs shared by every test sequence

The second coordinate on a coded range prescribes a continuous
sequence of desired answers. Two labels on one graph agree in their
second coordinates up to the first split of their first coordinates.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {I : Type} {π : ℕ → I} (L : Layout π)

def sheet : Set (X × Z) := {a | L.history a.1 a.2.1 = a.2.2}

theorem sheet_closed : IsClosed (sheet L) :=
  isClosed_eq (L.history_cont.comp (continuous_fst.prodMk
    (continuous_fst.comp continuous_snd))) (continuous_snd.comp continuous_snd)

def request (V : Tests) (a : Z) : X := fun k => a.2 (L.pos (k,some (V k)))

theorem request_cont (V : Tests) : Continuous (request L V) :=
  continuous_pi fun k => (continuous_apply (L.pos (k,some (V k)))).comp continuous_snd

theorem sheet_of_answers {V : Tests} {a : Z} {z : X}
    (mem : a ∈ range (L.code V)) (h : answers V z = request L V a) : (z,a) ∈ sheet L := by
  obtain ⟨x,rfl⟩ := mem
  apply L.code_history
  rw [h]
  funext k
  simp [request,Layout.code,Layout.tailBits]

theorem sheet_match {z : X} {a b : Z} (ha : (z,a) ∈ sheet L) (hb : (z,b) ∈ sheet L)
    (ne : a.1 ≠ b.1) : Match a b := by
  obtain ⟨n,h,d⟩ := Agree.split ne
  refine ⟨n,h,d,?_⟩
  change L.history z a.1 = a.2 at ha
  change L.history z b.1 = b.2 at hb
  rw [← ha,← hb]
  exact L.history_agree h z

open Forcing.Boolean
variable {B : Type} [CompleteBooleanAlgebra B]

theorem edge_meets (v w : Signal B) (r : Bits B) (b : B) :
    edge v w b ⊓ (meetsGraph v r (sheet L) ⊓ meetsGraph w r (sheet L)) ≤ b := by
  rw [edge,solid,iSup_inf_eq]
  refine iSup_le fun c => ?_
  rw [iSup_inf_eq]
  refine iSup_le fun k => le_of_points fun o h => ?_
  rw [o.inf,o.inf] at h
  obtain ⟨ne,col⟩ := k o h.1
  exact col (sheet_match L (graph_sound (sheet_closed L) h.2.1)
    (graph_sound (sheet_closed L) h.2.2) ne)

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
