import Formalizations.CHBracket.Targets
import Formalizations.CHBracket.Incidence
import Formalizations.CHBracket.LiftGraph
import Formalizations.CHBracket.DiagonalGround

/-!
# A fixed selector with cofinally many hits

First force a hit past any prescribed stage in the lifted forcing.
Then take the meet over all countable ordinals before reflecting
back. This order of operations gives the same real for every bound.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace MeasureAt
variable {κ : Cardinal.{0}} (M : MeasureAt κ) [OrderBot (Stage κ)]
open Forcing.Boolean Family Plan

variable {M} (p : M.Star) (K : Coordinates M.Later) (L : Layout K.schedule)
  (w : OmegaOne → Vertex (κ := κ) p.base)

def hit (z : Bits (B κ)) (η : OmegaOne) : B κ :=
  ⨆ x : (w η).parts, cone x.val.1 ⊓ meetsGraph (M.label p K x.val.2) z (sheet L)

def cofinalHits (z : Bits (B κ)) : B κ :=
  ⨅ ν, ⨆ η : Ici (ν : OmegaOne), hit p K L w z η.val

variable (v : OmegaOne → Tests → B κ)

def realizes : Prop :=
  ∀ η, ∀ x ∈ (w η).parts, cone x.1 ≤ target p K L v η x.2

theorem past_bound (hv : PartitionName v)
    (often : ∀ V ν, (⨆ η : Ici ν, v η.val V) = ⊤)
    (aim : realizes p K L w v) (ν : OmegaOne) :
    cone (M.plain p.base) ≤
      M.H (fun i => ⨆ η : Ici ν, hit p K L w (M.selector K i) η.val) := by
  refine cone_le_of_dense fun t l => ?_
  obtain ⟨q,k,V,program⟩ := ground_tests t
  have full : cone q.base ≤ ⨆ η : Ici ν, v η.val V := le_top.trans_eq (often V ν).symm
  obtain ⟨a,aq,η,va⟩ := cone_le_iSup_iff.mp full q.base le_rfl
  obtain ⟨c,ca,x,hx,cx⟩ := (w η.val).cover _ (aq.trans (base_mono (p := M.plain p.base) (k.trans l)))
  have mem := (le_inf ((cone_mono cx).trans (aim _ _ hx)) ((cone_mono ca).trans va)).trans
    (target_at p K L v hv η.val x.2 V)
  obtain ⟨d,dc,J,read⟩ := read_signal c (M.label p K x.2)
  have inside := read.inside (isCompact_range (L.code_cont V)).isClosed ((cone_mono dc).trans mem)
  obtain ⟨r,rq,e,want⟩ := program d (dc.trans (ca.trans aq)) (request L V ∘ J)
    ((request_cont L V).comp read.cont)
  have meets := M.lift_graph K read e (sheet_closed L) fun s y =>
    sheet_of_answers L (inside s) (want s y)
  have part : cone r ≤ M.H (fun _ => cone x.1) := by
    rw [M.constant_event,M.base_iff,e]
    exact cone_mono (dc.trans cx)
  refine ⟨r,rq.trans k,(M.lift_and part meets).trans (M.reflects.mpr
    (Eventually.of_forall fun i => le_iSup_of_le η ?_))⟩
  exact le_iSup_of_le (⟨x,hx⟩ : (w η.val).parts) le_rfl

theorem one_selector (hv : PartitionName v)
    (often : ∀ V ν, (⨆ η : Ici ν, v η.val V) = ⊤)
    (aim : realizes p K L w v) :
    ∃ d ≤ p.base, ∃ i, cone d ≤ cofinalHits p K L w (M.selector K i) := by
  let u (ν : OmegaOne) (i) := ⨆ η : Ici ν, hit p K L w (M.selector K i) η.val
  have small : #OmegaOne < κ := size_one.trans_lt M.large
  have allHits : cone (M.plain p.base) ≤ M.H (fun i => cofinalHits p K L w (M.selector K i)) :=
    (le_iInf (past_bound p K L w v hv often aim)).trans_eq (M.presentation.meet small u).symm
  exact cone_le_iSup_iff.mp (M.reflects_at _ _ allHits) p.base le_rfl

end MeasureAt

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
