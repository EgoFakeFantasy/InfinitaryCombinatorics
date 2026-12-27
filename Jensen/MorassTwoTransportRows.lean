import MorassTwoCarryLimit
import MorassTwoCoherentFront

/-! # Realizing the transported line as a narrow lower diagram

Both the old rows and the individual graphs survive the construction.
The terminal arrows have a common target, and their images still
cover that target after any bounded initial segment of marks.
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

set_predicate TransportEnd_d / morassTwoTransportEnd_m (κ D θ S R J F U) in M :=
  ⟪LowerFront_d(κ,D,θ,F,J) ∧ LimitArrows_d(F,θ,S,R,U) ∧
    ∃ P T w A, Carriers_d(D,θ,S,R,P) ∧ Enumeration_d(D,P,T,w) ∧
      Append_d(D,θ,F,w,A) ∧ TransportRegistry_d(D,θ,S,R,T,A,U) ∧
      ∀ i f, rd_entry0_sat_l(i,f,A) ↔ Gate_d(D,θ,P,T,w,i,f)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate TransportRows_d / morassTwoTransportRows_m () in M using I :=
  ⟪∀ ω κ D θ S R J, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → θ ∈ κ → NarrowLevels_d(D,θ,κ) →
    Transport_d(D,θ,S,R) → FrozenGaps_d(S,R) → RowBounds_d(D,S,R) →
    Formula.satisfies_isSuccessor_iff(J,θ) → ∃ F U, TransportEnd_d(κ,D,θ,S,R,J,F,U)⟫

theoremₛ Transport.realize_of_minimum (ctx : Transport Z D θ S R) (base : Base Z ω κ)
    (tk : M.mem θ κ) (width : NarrowLevels_d D θ κ) (least : CarrierMin_d D θ S R)
    (bounds : RowBounds_d D S R) (jt : M.SuccessorOf J θ) :
    ∃ F U, TransportEnd_d κ D θ S R J F U := by
  obtain ⟨P,c⟩ := carriers_ex Z D θ S R
  obtain ⟨T,w,num⟩ := (ctx.line_of_minimum least c).enumerate
  have small := ctx.small c base tk width
  have wk := num.small_width base tk width small (fun _ a => a) (fun p h => ⟨p,h,.inl rfl⟩)
  have e : Extension Z D θ P T w := ⟨num,ctx.room_at_marks bounds c⟩
  obtain ⟨F,A,add,top,n,enum,_,read⟩ := e.append width wk jt
  have row : TransportRow Z D θ S R P T F J w A :=
    ⟨ctx,bounds,c,num,top,jt.predecessor_mem,add,read⟩
  obtain ⟨U,reg⟩ := transport_registry Z D θ S R T A
  exact ⟨F,U,⟨jt,top.diag,add.1,n⟩,row.arrows reg,P,T,w,A,c,enum,add,reg,read⟩

theoremₛ Transport.realize (ctx : Transport Z D θ S R) (base : Base Z ω κ)
    (tk : M.mem θ κ) (width : NarrowLevels_d D θ κ) (freeze : FrozenGaps_d S R)
    (bounds : RowBounds_d D S R) (jt : M.SuccessorOf J θ) :
    ∃ F U, TransportEnd_d κ D θ S R J F U :=
  ctx.realize_of_minimum base tk width (fun _ => ctx.minimum freeze) bounds jt

def transportRows : Sentence := ⟨morassTwoTransportRows_m,morassTwoTransportRows_m_freeClosed⟩

theoremₛ transportRows_models (h : M.Models ZFC) : M.SatisfiesSentence transportRows := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoTransportRows_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ D θ S R J hw wk reg tk width t
  exact ((transport_iff Z).mp t).realize (show Base Z ω κ from ⟨h,hw,wk,reg⟩) tk width

theoremₛ transportRows_derives : Derives ZFC transportRows :=
  of_models (.zf .extensionality) fun _ => transportRows_models

theoremₛ transportRows_in_L_derives : Derives ZF (inL transportRows) :=
  in_L _ fun _ h => transportRows_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
