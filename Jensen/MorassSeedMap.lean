import MorassTraceCap

/-! # Restriction of a comparison to one carrier

The same change of seed is used on the main schedule and on a
full lower carrier. Keep the ambient graph for tracking collapsed
carriers, including the case where a lower hull covers its carrier.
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

structure SeedMap (Z : M.Models ZF) (ω κ i U B W s Y P j X V D R t k : M.Domain) : Prop where
  iso : Mc_iso_d Y P j
  tp : M.TransitiveSet P
  cut : Slice_d Y U X
  graph : ∀ x y, Rd_entry_d x y k → Rd_entry_d x y j
  src : Basis Z ω U B W s
  dst : Basis Z ω V D R t
  sy : Sync X V k W s R t
  base : ∀ {a b}, Copies_d k a b → (Shut_d B a ↔ Shut_d D b)
  cb : Shut_d B X
  cs : Shut_d s X
  ku : M.MemberSubset κ U
  kx : M.mem κ X
  ki : Rd_entry_d κ i k
  ix : M.MemberSubset i X
  idOn : FixedBy_d k i
  seg : M.MemberSubset i κ

theoremₛ seed_map (cc : Condensed Z ω U B W s κ p Y i P D R t m j)
    (ku : M.MemberSubset κ U) (ky : M.mem κ Y) :
    SeedMap Z ω κ i U B W s Y P j Y P D R t j :=
  ⟨cc.sy.iso,cc.tv,fun _ => ⟨fun x => ⟨x,cc.hull.1 _ x⟩,And.left⟩,fun _ _ e => e,
    cc.src,cc.dst,cc.sy,cc.base,cc.hull.2.1.2.2.2.1,cc.hull.2.1.2.2.2.2,ku,ky,
    cc.mark ky,cc.hull.2.1.1,cc.id,cc.db⟩

namespace SeedMap
variable (ctx : SeedMap Z ω κ i U B W s Y P j X V D R t k)
include ctx

theoremₛ lift_copy (cp : Copies_d k a b) : Copies_d j a b := by
  constructor
  · intro x m
    obtain ⟨y,n,e⟩ := cp.1 _ m
    exact ⟨y,n,ctx.graph _ _ e⟩
  intro y n
  obtain ⟨x,m,e⟩ := cp.2 _ n
  exact ⟨x,m,ctx.graph _ _ e⟩

theoremₛ along (e : Rd_entry_d x y k) (cp : Copies_d j A C) :
    M.mem x A ↔ M.mem y C := cp.at_edge ctx.iso (ctx.graph _ _ e)

theoremₛ lift_edge (e : Rd_entry_d x y j) (xu : M.mem x U) : Rd_entry_d x y k := by
  have xx := (ctx.cut _).mpr ⟨(ctx.iso.function.bound_l e).1,xu⟩
  obtain ⟨z,_,g⟩ := ctx.sy.iso.function.2.1 _ xx
  exact Transitions.value_unique ctx.iso.function (ctx.graph _ _ g) e ▸ g

theoremₛ image (pr : Projects k W s R t r v)
    (ai : M.MemberSubset a i) (cp : Copies_d k q n)
    (h : Hull_d U B r a q q H) :
    ∃ J, Copies_d k H J ∧ Hull_d V D v a n n J := by
  have mir : Mirror X V k B D r v := ⟨ctx.sy.iso,ctx.base,(ctx.sy.cut pr).toMatch⟩
  have qx := cp.left ctx.sy.iso
  have hx := h.2.2 X ⟨sub_comp ai ctx.ix,qx,qx,ctx.cb,ctx.cs.mono pr.src.1⟩
  exact mir.copy_hull Z (ctx.idOn.sub ai).copy cp cp h hx
    ctx.dst.base.shut (ctx.dst.top.shut.mono pr.dst.1)

theoremₛ project (pr : Projects k W s R t r v)
    (ai : M.MemberSubset a i) (cp : Copies_d k q n) (h : Hull_d U B r a q q H)
    (g : Hull_d V D v a n n J) : Copies_d j H J := by
  obtain ⟨K,hk,l⟩ := ctx.image pr ai cp h
  exact l.unique Z g ▸ ctx.lift_copy hk

theoremₛ lift_twin (tw : Twin_d k e f) : Twin_d j e f := by
  obtain ⟨a,b,d,l,m,h,g,p,q⟩ := tw
  exact ⟨a,b,d,l,m,h,g,ctx.lift_copy p,ctx.lift_copy q⟩

theoremₛ push (cp : Copies_d j A C) (es : M.mem e s) (act : On_d e A) :
    ∃ f, M.mem f t ∧ Twin_d k e f ∧ On_d f C := by
  have ex : On_d e X := by
    obtain ⟨a,b,u,d⟩ := act
    obtain ⟨p,q,r,pu,_⟩ := ctx.src.top e es
    obtain ⟨rfl,rfl⟩ := rule_unique u r
    exact ⟨a,b,u,fun z m => (ctx.cut _).mpr ⟨cp.left ctx.iso _ (d _ m),pu _ m⟩⟩
  obtain ⟨f,ft,g⟩ := ctx.sy.push _ es ex
  exact ⟨f,ft,g,((ctx.lift_twin g).on_iff ctx.iso cp).mp act⟩

theoremₛ pred_up (cp : Copies_d j A C) (a : ActivePred_d W s A r) :
    ∃ v, ActivePred_d R t C v ∧ Projects k W s R t r v := by
  obtain ⟨e,es,h,p⟩ := a
  obtain ⟨f,ft,tw,b⟩ := ctx.push cp es h
  obtain ⟨v,g⟩ := pred_ex Z R t f
  exact ⟨v,⟨f,ft,b,g⟩,ctx.sy.pull_pred es ft tw p g⟩

theoremₛ pred_down (cp : Copies_d j A C) (a : ActivePred_d R t C v) :
    ∃ r, ActivePred_d W s A r ∧ Projects k W s R t r v := by
  obtain ⟨f,ft,h,p⟩ := a
  obtain ⟨e,es,tw⟩ := ctx.sy.pull _ ft
  obtain ⟨r,g⟩ := pred_ex Z W s e
  exact ⟨r,⟨e,es,((ctx.lift_twin tw).on_iff ctx.iso cp).mpr h,g⟩,ctx.sy.pull_pred es ft tw g p⟩

end SeedMap

end InfinitaryCombinatorics.Jensen.Morass
