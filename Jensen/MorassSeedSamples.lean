import MorassSeedMap

/-! # Changing coordinates on all finite requests

The relation on a pair of hulls is a proof parameter. Applications
instantiate it by first-order predicates on the two actual hulls.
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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Sample_d / sampleMorass_m (ω κ U W s X v q) in M using I :=
  ⟪ActivePred_d(W,s,X,v) ∧ Finite_d(ω,q) ∧ Incl_d(q,U) ∧ Incl_d(q,X) ∧ κ ∈ q⟫

theoremₛ Sample_d.mono (h : Sample_d (pairs Z) ω κ U W s X v q)
    (xy : M.MemberSubset X Y) : Sample_d (pairs Z) ω κ U W s Y v q :=
  ⟨h.1.mono xy,h.2.1,h.2.2.1,sub_comp h.2.2.2.1 xy,h.2.2.2.2⟩

def Checks (Z : M.Models ZF) (ω κ U B W s X a : M.Domain)
    (answer : M.Domain → M.Domain → Prop) : Prop :=
  ∀ r q, Sample_d (pairs Z) ω κ U W s X r q →
    ∀ H I, Hull_d U B r κ q q H → Hull_d U B r a q q I → answer H I

namespace SeedMap
variable (ctx : SeedMap Z ω κ i U B W s Y P j X V D R t k)
include ctx

theoremₛ forward_sample (cp : Copies_d j A C)
    (a : Sample_d (pairs Z) ω κ U W s A r q) :
    ∃ v n, Sample_d (pairs Z) ω i V R t C v n ∧ Projects k W s R t r v ∧ Copies_d k q n := by
  obtain ⟨v,b,pr⟩ := ctx.pred_up cp a.1
  have qx : M.MemberSubset q X := fun z m =>
    (ctx.cut _).mpr ⟨cp.left ctx.iso _ (a.2.2.2.1 _ m),a.2.2.1 _ m⟩
  obtain ⟨n,f⟩ := copy_ex Z ctx.sy.iso qx
  exact ⟨v,n,⟨b,f.finite Z ctx.src.hw ctx.sy.iso a.2.1,f.right ctx.sy.iso,
    ((ctx.lift_copy f).sub ctx.iso cp).mp a.2.2.2.1,
    (f.at_edge ctx.sy.iso ctx.ki).mp a.2.2.2.2⟩,pr,f⟩

theoremₛ back_sample (cp : Copies_d j A C)
    (a : Sample_d (pairs Z) ω i V R t C v n) :
    ∃ r q, Sample_d (pairs Z) ω κ U W s A r q ∧ Projects k W s R t r v ∧ Copies_d k q n := by
  obtain ⟨r,b,pr⟩ := ctx.pred_down cp a.1
  obtain ⟨q,f⟩ := copy_back Z ctx.sy.iso a.2.2.1
  exact ⟨r,q,⟨b,f.finite_back Z ctx.src.hw ctx.sy.iso a.2.1,sub_comp (f.left ctx.sy.iso) ctx.cut.right,
    ((ctx.lift_copy f).sub ctx.iso cp).mpr a.2.2.2.1,
    (f.at_edge ctx.sy.iso ctx.ki).mpr a.2.2.2.2⟩,pr,f⟩

theoremₛ checks {L₁ L₂ L₃ : M.Domain → M.Domain → Prop} (cp : Copies_d j A C)
    (ai : M.MemberSubset a i)
    (big : Checks Z ω κ U B W s Y i L₁)
    (rule : ∀ {H J I M' N}, L₁ H J → Copies_d j J M' → Copies_d j I N →
      M.MemberSubset I J → M.MemberSubset J H → (L₂ H I ↔ L₃ M' N)) :
    Checks Z ω κ U B W s A a L₂ ↔ Checks Z ω i V D R t C a L₃ := by
  have source {r q} (request : Sample_d (pairs Z) ω κ U W s A r q) :=
    ctx.src.cut (request.1.earlier ctx.src.ord).1.1
  have go {r q H J I K N v n}
      (request : Sample_d (pairs Z) ω κ U W s A r q) (pr : Projects k W s R t r v)
      (f : Copies_d k q n) (h : Hull_d U B r κ q q H)
      (g : Hull_d U B r i q q J) (l : Hull_d U B r a q q I)
      (b : Hull_d V D v i n n K) (d : Hull_d V D v a n n N) : L₂ H I ↔ L₃ K N :=
    rule (big r q (request.mono (cp.left ctx.iso)) _ _ h g)
      (ctx.project pr (sub_id _) f g b) (ctx.project pr ai f l d)
      (l.seed_mono g ai) (g.seed_mono h ctx.seg)
  constructor
  · intro ok v n request K N b d
    obtain ⟨r,q,u,pr,f⟩ := ctx.back_sample cp request
    have qu := u.2.2.1
    obtain ⟨_,h⟩ := (source u).hull ctx.ku qu qu
    obtain ⟨_,g⟩ := (source u).hull (sub_comp ctx.seg ctx.ku) qu qu
    obtain ⟨_,l⟩ := (source u).hull (sub_comp (sub_comp ai ctx.seg) ctx.ku) qu qu
    exact (go u pr f h g l b d).mp (ok r q u _ _ h l)
  intro ok r q u H I h l
  obtain ⟨v,n,request,pr,f⟩ := ctx.forward_sample cp u
  obtain ⟨_,g⟩ := (source u).hull (sub_comp ctx.seg ctx.ku) u.2.2.1 u.2.2.1
  obtain ⟨_,_,b⟩ := ctx.image pr (sub_id _) f g
  obtain ⟨_,_,d⟩ := ctx.image pr ai f l
  exact (go u pr f h g l b d).mpr (ok v n request _ _ b d)

end SeedMap

end InfinitaryCombinatorics.Jensen.Morass
