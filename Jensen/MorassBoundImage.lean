import MorassTraceBounds

/-! # Images of bound-reflecting sets

Work with an arbitrary subfamily of the collapsing set. This lets a
smaller source keep the same bounds when factored through a larger one.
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

theoremₛ RequestedCut_d.pull (req : RequestedCut_d R t v n) (Z : M.Models ZF)
    (sy : Sync X V j W s R t) (cp : Copies_d j q n) :
    ∃ r, Projects j W s R t r v ∧ RequestedCut_d W s r q := by
  rcases req with empty|⟨f,ft,a,p⟩
  · have seg (W s : M.Domain) : Seg_d W s v :=
      ⟨fun x m => (empty x m).elim,fun x m => (empty x m).elim⟩
    exact ⟨v,⟨seg W s,seg R t,fun {_ _} _ _ _ =>
      ⟨fun m => (empty _ m).elim,fun m => (empty _ m).elim⟩⟩,.inl empty⟩
  obtain ⟨e,es,k⟩ := sy.pull f ft
  obtain ⟨r,u⟩ := pred_ex Z W s e
  exact ⟨r,sy.pull_pred es ft k u p,.inr ⟨e,es,(k.on_iff sy.iso cp).mpr a,u⟩⟩

theoremₛ ReflectedBounds_d.image (h : ReflectedBounds_d (pairs Z) ω B W s β Y)
    (hw : M.IsOmega ω) (sy : Sync X V j W s R t)
    (base : ∀ {a b}, Copies_d j a b → (Shut_d B a ↔ Shut_d D b))
    (tv : M.TransitiveSet V) (bc : Shut_d B X) (sc : Shut_d s X)
    (tr : OrdinalTrace_d j V β δ) (copy : Copies_d j Y T) :
    ReflectedBounds_d (pairs Z) ω D R t δ T := by
  intro n fn' sub y yd yt v req
  obtain ⟨q,cp⟩ := copy_back Z sy.iso (sub_comp sub (copy.right sy.iso))
  obtain ⟨z,zb,_,zy⟩ := tr.back sy.iso yd
  obtain ⟨r,pr,valid⟩ := req.pull Z sy cp
  obtain ⟨b,bb,lb,bm,hb⟩ := h q (cp.finite_back Z hw sy.iso fn')
    ((cp.sub sy.iso copy).mpr sub) z zb ((copy.at_edge sy.iso zy).mpr yt) r valid
  obtain ⟨b',bd,edge⟩ := tr.forward sy.iso bb (copy.left sy.iso _ bm)
  have mir : Mirror X V j B D r v := ⟨sy.iso,base,(sy.cut pr).toMatch⟩
  exact ⟨b',bd,(sy.iso.member _ _ _ _ zy edge).mp lb,(copy.at_edge sy.iso edge).mp bm,
    tr.transfer Z mir tv bc (sc.mono pr.src.1) cp hb edge⟩

theoremₛ ReflectedBounds_d.prior (h : ReflectedBounds_d (pairs Z) ω D R t δ V)
    (basis : Basis Z ω V D R t) (o : M.IsOrdinal δ) (sub : M.MemberSubset δ V) :
    Prior_d (pairs Z) ω V D R t δ := by
  intro v old q fin qv z zd
  obtain ⟨e,et,pred⟩ := old.pred Z basis.ord
  obtain ⟨a,c,k,av,_⟩ := basis.top _ et
  obtain ⟨b,bd,l,_,f⟩ := h.before basis et ⟨a,c,k,av⟩ pred fin qv zd (sub _ zd)
  exact ⟨b,bd,(o.mem bd).transitive _ l,f⟩

end InfinitaryCombinatorics.Jensen.Morass
