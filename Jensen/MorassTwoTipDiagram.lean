import MorassTwoTipFork

/-! # Directedness and the horizontal diagram

For a limit target j choose k above the proper values of the two
endpoint labels. The same map sending k to j is a final factor
for both legs. No cofinality restriction on j is needed.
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

namespace TipRows
variable (ctx : TipRows Z D H)
include ctx

theoremₛ factor_above (jh : M.mem j H) (cj : Cell_d D j w A) (ij : M.mem i j)
    (p : Rd_entry_d i f A) :
    ∃ l, M.mem l j ∧ ∀ k, M.mem k j → M.mem l k →
      M.mem i k ∧ ∀ v B h, Cell_d D k v B → Tip_d k j h →
        ∃ q, Rd_entry_d i q B ∧ Product_d q h f := by
  obtain ⟨_,t,it,tj,d⟩ := (ctx.leg jh cj).mp p
  have oj := ctx.ord.mem jh
  rcases tj with rfl|tj
  · refine ⟨i,ij,fun k kj ik => ⟨ik,?_⟩⟩
    intro v B h ck e
    obtain ⟨_,r,u⟩ := ctx.pick (ctx.ord.transitive _ jh _ kj) ck ik (.inr ik) (.inl rfl)
    exact ⟨_,r,u.compose Z (oj.mem kj) ik e d e.hit⟩
  refine ⟨t,tj,fun k kj tk => ?_⟩
  have ik := it.inside (oj.mem kj) tk
  refine ⟨ik,?_⟩
  intro v B h ck e
  obtain ⟨_,r,u⟩ := ctx.pick (ctx.ord.transitive _ jh _ kj) ck ik it (.inr tk)
  exact ⟨_,r,u.compose Z (oj.mem kj) ik e d (e.fix _ tk)⟩

theoremₛ join (jh : M.mem j H) (cj : Cell_d D j w A) (lim : M.IsLimitOrdinal j)
    (ij : M.mem i j) (p : Rd_entry_d i f A) (q : Rd_entry_d i g A) : Morass.Join_d D i j A f g := by
  obtain ⟨l,lj,e⟩ := ctx.factor_above jh cj ij p
  obtain ⟨r,rj,t⟩ := ctx.factor_above jh cj ij q
  obtain ⟨k,kj,lk,rk⟩ := higher Z lim lj rj
  obtain ⟨v,B,ck⟩ := ctx.cell (ctx.ord.transitive _ jh _ kj)
  obtain ⟨h,u,d⟩ := ctx.pick jh cj kj (.inr kj) (.inl rfl)
  obtain ⟨_,a,b⟩ := (e k kj lk).2 _ _ _ ck d
  obtain ⟨_,c,s⟩ := (t k kj rk).2 _ _ _ ck d
  exact ⟨k,kj,(e k kj lk).1,v,B,h,_,_,ck,u,a,c,b,s⟩

theoremₛ diagram : Diagram_d D H := by
  refine ⟨ctx.table.1,?_⟩
  intro j jh w A cj
  have sj := (ctx.row jh cj).1
  have oj := ctx.ord.mem jh
  refine ⟨KP.successor_isOrdinal (ZF.modelsKP Z) oj sj,⟨j,sj.predecessor_mem⟩,
    fun z => ⟨j,z,sj⟩,?_,fun _ kj _ _ ck _ => ctx.triangle jh cj kj ck,
    fun _ _ _ _ ci => ctx.fork jh cj ci,fun l _ ij _ _ => ctx.join jh cj l ij,?_⟩
  · intro i ij u B ci f p
    obtain ⟨_,t,it,tj,d⟩ := (ctx.leg jh cj).mp p
    exact d.arrow Z oj it tj (ctx.row (ctx.ord.transitive _ jh _ ij) ci).1 sj
  intro i ij y yw
  exact ⟨i,ij,ctx.cover jh cj ij yw⟩

theoremₛ stage : Stage Z D H := ⟨ctx.ord,ctx.diagram⟩

theoremₛ low (lim : M.IsLimitOrdinal H) : Low_d H D :=
  fun _ jh _ _ cj => below_limit Z lim jh (ctx.row jh cj).1

theoremₛ label (ih : M.mem i H) : Label_d D i x ↔ Le_d x i := by
  constructor
  · rintro ⟨_,_,c,m⟩
    exact (Le_d.pred Z (ctx.row ih c).1).mp m
  intro l
  obtain ⟨_,_,c⟩ := ctx.cell ih
  exact ⟨_,_,c,(Le_d.pred Z (ctx.row ih c).1).mpr l⟩

theoremₛ arrow (jh : M.mem j H) :
    Leg_d D i j f ↔ M.mem i j ∧ TipLeg_d i j f := by
  constructor
  · rintro ⟨_,_,_,c,p⟩
    exact (ctx.leg jh c).mp p
  intro h
  obtain ⟨_,_,c⟩ := ctx.cell jh
  exact ⟨h.1,_,_,c,(ctx.leg jh c).mpr h⟩

theoremₛ critical (ah : M.mem a H) (ia : M.mem i a) :
    Critical_d D i x ↔ x = i := by
  have ih := ctx.ord.transitive _ ah _ ia
  have oi := ctx.ord.mem ih
  constructor
  · rintro ⟨j,w,A,e,y,s,ci,xw,p,_,r,n⟩
    have jh := (Le_d.succ_le Z s (KP.successor_isOrdinal (ZF.modelsKP Z) oi s)
      (ctx.ord.mem ah) ia).inside ctx.ord ah
    obtain ⟨_,_,_,_,d⟩ := (ctx.arrow jh).mp p
    rcases pred_cases Z (ctx.row ih ci).1 xw with eq|l
    · exact eq
    have eq := d.value Z (d.fix _ l) r
    exact (n (eq ▸ xw)).elim
  rintro rfl
  obtain ⟨w,A,ci⟩ := ctx.cell ih
  have s := (ctx.row ih ci).1
  have wh := (Le_d.succ_le Z s (KP.successor_isOrdinal (ZF.modelsKP Z) oi s)
      (ctx.ord.mem ah) ia).inside ctx.ord ah
  obtain ⟨_,d⟩ := tip Z ctx.ord ih wh
  have iw := s.predecessor_mem
  exact ⟨w,_,_,_,w,s,ci,iw,(ctx.arrow wh).mpr ⟨iw,w,.inr iw,.inl rfl,d⟩,d.fix,d.hit,
    KP.mem_irrefl_d (ZF.modelsKP Z) _⟩

end TipRows

end InfinitaryCombinatorics.Jensen.MorassTwo
