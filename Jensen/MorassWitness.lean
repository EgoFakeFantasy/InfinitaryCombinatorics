import MorassAllRequests

/-! # Reading one simultaneous witness

The lower recovery tests apply to every visible earlier layer,
including transitive targets of small collapses.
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

structure Witness (Z : M.Models ZF) (ω T A κ β U L B W E s p i X Q : M.Domain) : Prop where
  top : TopSpan Z ω T A κ β U L B W E s p
  ik : M.mem i κ
  h : WitnessHull_d (pairs Z) ω A κ β U B W s p i X
  ext : ∀ z, M.mem z Q ↔ M.mem z X ∨ z = β

theoremₛ CarrierStage_d.recover (h : CarrierStage_d (pairs Z) ω κ U V D R t Q i X)
    (sub : M.MemberSubset X Q) : Recovery_d (pairs Z) ω κ V D R t X i := by
  intro r seg q fq _ qx H J u g z zh zx
  exact (h.1 q fq (sub_comp qx sub) z (sub _ zx) z (sub _ zx) r seg H J u g).1 zh

theoremₛ CarrierStage_d.exact (h : CarrierStage_d (pairs Z) ω κ U V D R t Q i X)
    (sub : M.MemberSubset X Q) (cq : M.mem c Q) (seg : Seg_d R t r)
    (fq : Finite_d (pairs Z) ω q) (qx : M.MemberSubset q X)
    (u : Hull_d V D r κ q q H) (g : Hull_d V D r i q q J) :
    ExactCaps_d c X H J :=
  fun b _ bx => (h.1 _ fq (sub_comp qx sub) b (sub _ bx) c cq r seg _ _ u g).2

namespace Witness
variable (lit : Witness Z ω T A κ β U L B W E s p i X Q)
include lit

theoremₛ sub : M.MemberSubset X Q := fun _ m => (lit.ext _).mpr (.inl m)

theoremₛ bd : M.mem β Q := (lit.ext _).mpr (.inr rfl)

theoremₛ all : CombinedStage_d (pairs Z) ω A κ β U B W s Q i X :=
  lit.h.all lit.top lit.ext

theoremₛ floor : Floor_d (pairs Z) ω U X := by
  have top := lit.top
  obtain ⟨_,⟨_,a⟩,b,_⟩ := top.arc.read.mp top.loc.1
  exact b.closed top.arc.hw a lit.h.1.1 lit.h.1.2.1.2.2.2.1

theoremₛ lower (hb : M.mem η β) (hx : M.mem η X) (kh : M.mem κ η)
    (v : Layer_d (pairs Z) ω η V N) (b : Level_d A V N D R F) :
    CarrierStage_d (pairs Z) ω κ U V D R F Q i X :=
  (lit.all.2 _ (lit.sub _ hx) (.inr hb) kh).2.2 hb |>.read lit.top.arc v b

theoremₛ horizon : Horizon_d (pairs Z) ω κ β X := by
  have sm := lit.top.sm
  constructor
  · intro z zb zx
    obtain ⟨η,hb,hq,d⟩ := (lit.all.2 _ lit.bd (.inl rfl) sm.1).1.1 _ zb
      (lit.sub _ zx) (sm.2.2 _ zb)
    exact ⟨η,hb,hq,d⟩
  intro α ab ax ka
  have h := (lit.all.2 _ (lit.sub _ ax) (.inr ab) ka).1
  exact ⟨fun _ m n => h.1 _ m (lit.sub _ n),h.2⟩

end Witness

end InfinitaryCombinatorics.Jensen.Morass
