import MorassEnlargement

/-! # Simultaneous finite capture below an active instruction

Choose a predecessor active at the original seed, late enough
to contain the specified instruction and to capture the entire
finite set at the enlarged seed.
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

namespace Enlargement
variable (big : Enlargement Z ω T A κ β U L B W E s p i X r a Y)
include big

theoremₛ capture (er : M.mem e r) (fin : Finite_d (pairs Z) ω q)
    (qy : M.MemberSubset q Y) :
    ∃ w n H J, ActivePred_d W s X w ∧ M.mem e w ∧
      (∀ z, M.mem z n ↔ M.mem z p ∨ z = κ) ∧ Sample_d (pairs Z) ω κ U W s X w n ∧
      Hull_d U B w κ n n H ∧ Hull_d U B w a n n J ∧
      M.MemberSubset q J ∧ M.MemberSubset J Y := by
  have src := big.src
  obtain ⟨t,K,old,k,qk⟩ := cut_capture (src.cut big.seg.1) big.op big.hull fin qy
  obtain ⟨f,fr,ef⟩ := big.op.higher _ er
  obtain ⟨v,pr⟩ := pred_ex Z W r f
  obtain ⟨d,ds,on',w,pred,vw,tw⟩ := common_predecessor Z src.ord big.reach big.op
    (pr.earlier (src.ord.sub big.seg.1) fr) old
  have active : ActivePred_d W s X w := ⟨d,ds,on',pred⟩
  have wr : M.MemberSubset w r := fun z m =>
    big.seg.2 d (big.reach.hit ds on') _ ((pred z).mp m).1 ((pred z).mp m).2
  obtainₛ n, add := ⟪p ∪ {κ}⟫
  have nx : M.MemberSubset n X := fun _ m =>
    ((add _).mp m).elim (big.cmp.1.2.1.2.1 _) (fun e => e.symm ▸ big.kx)
  have nu := sub_comp nx big.cmp.1.1
  have ku := big.std.1.2.2.1.1
  have low := src.cut (active.earlier src.ord).1.1
  obtain ⟨H,h⟩ := low.hull ku nu nu
  obtain ⟨J,g⟩ := low.hull (sub_comp big.ak ku) nu nu
  have pj : M.MemberSubset p J := fun _ m => g.2.1.2.1 _ ((add _).mpr (.inl m))
  have ny := sub_comp nx big.sub
  exact ⟨w,n,H,J,active,vw _ ((pr _).mpr ⟨er,ef⟩),add,
    ⟨active,ZF.finite_insert_l (pairs Z) Z big.arc.hw big.std.1.1 add,nu,nx,
      (add _).mpr (.inr rfl)⟩,h,g,sub_comp qk (k.below g tw g.2.1.1 pj pj),
    g.below big.hull wr big.hull.2.1.1 ny ny⟩

theoremₛ bound (old : Earlier_d W r v) (fin : Finite_d (pairs Z) ω q)
    (qy : M.MemberSubset q Y) (h : Hull_d U B v κ q q H) : Caps_d β X H := by
  obtain ⟨e,er,pr⟩ := old.pred Z (big.src.ord.sub big.seg.1)
  obtain ⟨w,n,K,J,a,ew,_,sample,k,g,qj,_⟩ := big.capture er fin qy
  obtain ⟨I,u⟩ := (big.src.cut (a.earlier big.src.ord).1.1).hull
    (sub_comp (big.kl.1.transitive _ big.ik) big.std.1.2.2.1.1)
    sample.2.2.1 sample.2.2.1
  obtain ⟨b,bb,bx,cap⟩ := (big.cmp.2.2.2.2 _ _ sample _ _ k u).1
  have vw : M.MemberSubset v w := fun z m => (a.earlier big.src.ord).1.2 _ ew z
    (big.seg.1 _ ((pr z).mp m).1) ((pr z).mp m).2
  have qk := sub_comp qj (g.seed_mono k big.ak)
  have sub := h.below k vw k.2.1.1 qk qk
  exact ⟨b,bb,bx,fun _ zb zh => cap _ zb (sub _ zh)⟩

end Enlargement

end InfinitaryCombinatorics.Jensen.Morass
