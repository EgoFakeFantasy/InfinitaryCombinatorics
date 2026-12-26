import MorassTwoPickAction
import MorassTwoCountTerminal

/-! # A small subregistry with exactly the same terminal actions

Realization gives a representative for every legal composition.
After selection this representative is unique. The level projection
is unchanged because equal actions agree on the strict source.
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


theoremₛ entry_at_top (h : Append_d U H T θ P) (ih : M.mem i H) :
    Leg_d T i H m ↔ Rd_entry_d i m P := by
  refine ⟨?_,fun e => ⟨ih,_,_,h.last,e⟩⟩
  rintro ⟨_,_,_,c,e⟩
  exact ((h.2 _ _).mp c).2 ▸ e

theoremₛ ProjectedEnd_d.trim (v : ProjectedEnd_d D U V A H θ J G T) (Z : M.Models ZF)
    (choice : M.Models ZFC) (st : Stages_d D U H) : ∃ S, TrimEnd_d D U H θ T S := by
  obtain ⟨P,app⟩ := v.1
  obtainₛ Y, y := ⟪⋃P⟫
  obtainₛ K, k := ⟪⋃Y⟫
  obtain ⟨C,sel⟩ := ZFC.selector_l choice (pairs Z) K
  have sub (i m) (e : Rd_entry_d i m P) := (rd_entry_bound_l y k e).2
  obtain ⟨Q,cut⟩ := trim_registry Z D U P C H
  obtain ⟨S,add⟩ := append_row Z U H θ Q
  refine ⟨S,⟨Q,add⟩,?_⟩
  intro i ih a B ci
  have oa := st.ord ih ci
  have look (m) : Leg_d S i H m ↔ PickAction_d D P C i a m := by
    refine (entry_at_top add ih).trans ((cut _ _).trans ⟨?_,fun h => ⟨ih,_,_,ci,h⟩⟩)
    rintro ⟨_,_,_,c,h⟩
    exact (st.1.eq ih c ci).1 ▸ h
  have legal (m) (e : Rd_entry_d i m P) : Embedding_d D a θ m :=
    ((v.2.2.2.2 _ ih _ _ ci).1 _ ((entry_at_top app ih).mpr e)).1
  refine ⟨fun m l => (entry_at_top app ih).mpr ((look m).mp l).entry,?_,?_⟩
  · intro m h
    obtain ⟨n,p,e⟩ := pick_action Z sel sub oa legal ((entry_at_top app ih).mp h)
    exact ⟨n,(look n).mpr p,e⟩
  intro m n h g e
  have l := (look m).mp h
  have r := (look n).mp g
  exact l.unique r Z sel sub oa (legal _ l.entry) (legal _ r.entry) e

namespace TrimEnd_d
variable (trim : TrimEnd_d D U H θ T S)
include trim

theoremₛ realizes (v : Realizes_d D U A H θ T) :
    Realizes_d D U A H θ S := by
  intro i ih a B c
  obtain ⟨l,m,_⟩ := trim.2 _ ih _ _ c
  obtain ⟨d,e⟩ := v _ ih _ _ c
  refine ⟨fun _ j => d _ (l _ j),?_⟩
  intro g t
  obtain ⟨_,h,q⟩ := e _ t
  obtain ⟨_,n,r⟩ := m _ h
  exact ⟨_,n,q.trans r⟩

theoremₛ light (ctx : SmallAtlas Z ω κ D J U H A θ) (v : Realizes_d D U A H θ T) :
    Light_d (pairs Z) κ S H := by
  intro u B c i ih
  obtain ⟨a,C,ci⟩ := ctx.data.1.1.cell ih
  obtain ⟨_,fib⟩ := fibre_ex Z B i
  obtain ⟨l,_,u⟩ := trim.2 _ ih _ _ ci
  refine ⟨_,fib,ctx.few ci ?_ ?_⟩
  · exact fun _ _ h k => u _ _ ⟨ih,_,_,c,(fib _).mp h⟩ ⟨ih,_,_,c,(fib _).mp k⟩
  exact fun _ h => (v _ ih _ _ ci).1 _ (l _ ⟨ih,_,_,c,(fib _).mp h⟩)

end TrimEnd_d

end InfinitaryCombinatorics.Jensen.MorassTwo
