import MorassSpanning

/-! # Generation at the first covering cut

The collapse of a covering hull still contains β, since β is
fixed pointwise. Its image is generated over κ, so minimality
identifies both the carrier and the cut.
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

theoremₛ Generates_d.spans (g : Generates_d (pairs Z) ω U B s κ p)
    (bu : M.MemberSubset β U) : Spans_d (pairs Z) ω U B s κ β :=
  ⟨p,g.1,g.2.2.1.2.1,fun Y c => sub_comp bu (g.2.2.2 Y c)⟩

theoremₛ FirstSpan_d.generate (h : FirstSpan_d (pairs Z) ω A κ β U L B W E s)
    (H : Hierarchy Z ω A) (o : M.IsOrdinal β) (kb : M.mem κ β) (kl : M.IsLimitOrdinal κ) :
    ∃ p, Generates_d (pairs Z) ω U B s κ p := by
  obtain ⟨p,fp,pu,get⟩ := h.2.2.2.2.1
  have src := (H.good h.1).toBasis.cut h.2.2.2.1.1
  obtain ⟨X,k⟩ := src.hull (sub_comp (o.transitive _ kb) h.2.1) pu pu
  obtain ⟨V,N,D,R,F,t,j,l,vu,cut,g⟩ := H.collapse h.1 h.2.2.2.1 k.1
    k.2.1.2.2.2.1 k.2.1.2.2.2.2
  obtain ⟨m,cp⟩ := copy_ex Z g.sy.iso k.2.1.2.1
  have dst := (H.good l).toBasis.cut cut.1
  have cc : Condensed Z ω U B W s κ p X κ V D R t m j :=
    ⟨src,dst,kl,sub_id _,k,fun _ z _ => z,g.sy,g.base,(H.good l).tr,cp⟩
  have gen : Generates_d (pairs Z) ω V D t κ m := ⟨cp.finite Z src.hw g.sy.iso fp,cc.gen⟩
  have bv := (fixes_transitive Z g.sy.iso cc.tv o.transitive (get _ k.2.1)).copy.right g.sy.iso
  rcases vu with rfl|lt
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := H.unique h.1 l
    have ts := g.sy.not_longer Z (H.good h.1).ord h.2.2.2.1 cut
    have eq := (earlier_or_eq Z (cut.between h.2.2.2.1.1 ts)).resolve_left
      (fun old => h.2.2.2.2.2 _ old (Generates_d.spans gen bv))
    exact ⟨m,eq ▸ gen⟩
  exact (h.2.2.1 V lt ⟨bv,N,D,R,F,l,(Generates_d.spans gen bv).mono cut.1⟩).elim

theoremₛ FirstSpan_d.standard (h : FirstSpan_d (pairs Z) ω A κ β U L B W E s)
    (H : Hierarchy Z ω A) (o : M.IsOrdinal β) (kb : M.mem κ β) (kl : M.IsLimitOrdinal κ) :
    ∃ p, Standard_d (pairs Z) ω U L B s κ p := by
  obtain ⟨_,gen⟩ := h.generate H o kb kl
  exact standard_ex Z (H.good h.1).hw (H.good h.1).well gen

theoremₛ FirstSpan_d.no_last (h : FirstSpan_d (pairs Z) ω A κ β U L B W E s)
    (H : Hierarchy Z ω A) (es : M.mem e s) : ∃ f, M.mem f s ∧ Rd_entry_d e f W := by
  apply Classical.byContradiction
  intro n
  have src := (H.good h.1).toBasis.cut h.2.2.2.1.1
  obtain ⟨p,fp,pu,get⟩ := h.2.2.2.2.1
  obtain ⟨r,g⟩ := pred_ex Z W s e
  obtain ⟨m,l,k,_,lu,_,fl⟩ := src.top e es
  obtainₛ q, add := ⟪p ∪ l⟫
  have fq := ZF.finite_union_l (pairs Z) Z src.hw fp fl add
  have qu : M.MemberSubset q U := fun x xq => ((add x).mp xq).elim (pu x) (lu x)
  refine h.2.2.2.2.2 r (g.earlier src.ord es) ⟨q,fq,qu,?_⟩
  intro Y c
  have py : M.MemberSubset p Y := fun x xp => c.2.1 x ((add x).mpr (Or.inl xp))
  refine get _ ⟨c.1,py,py,c.2.2.2.1,?_⟩
  intro f fs a d rule ay
  rcases src.ord.cmp fs es with eq|fe|ef
  · subst f
    obtain ⟨rfl,rfl⟩ := rule_unique k rule
    exact fun x xl => c.2.1 x ((add x).mpr (Or.inr xl))
  · exact c.2.2.2.2 f ((g f).mpr ⟨fs,fe⟩) a d rule ay
  exact (n ⟨f,fs,ef⟩).elim

theoremₛ FirstSpan_d.openCut (h : FirstSpan_d (pairs Z) ω A κ β U L B W E s)
    (arc : Archive Z ω T A) (lim : M.IsLimitOrdinal β) (kb : M.mem κ β)
    (wk : M.mem ω κ) (kl : M.IsLimitOrdinal κ) : OpenCut W s := by
  refine ⟨?_,fun _ es => h.no_last arc.hierarchy es⟩
  apply Classical.byContradiction
  intro empty
  have hw := arc.hw
  have wo := hw.isOrdinal (ZF.modelsKP Z)
  obtain ⟨p,fp,gen⟩ := h.generate arc.hierarchy lim.1 kb kl
  have pu := gen.2.1.2.1
  have ku := h.2.1 _ kb
  obtain ⟨_,⟨γ,l⟩,base,_⟩ := arc.read.mp h.1
  have full {X} (c : Floor_d (pairs Z) ω U X) (ix : M.MemberSubset κ X)
      (px : M.MemberSubset p X) : M.MemberSubset U X :=
    gen.2.2 X ⟨ix,px,px,c.shut base,fun e m => (empty ⟨e,m⟩).elim⟩
  rcases l.cases wo with eq|⟨δ,V,N,d,v,_,step,_⟩|⟨wg,lg⟩
  · subst γ
    have kw : M.mem κ ω := l.start.1 ▸ ku
    exact KP.mem_irrefl_d (ZF.modelsKP Z) _ (kl.1.transitive _ wk _ kw)
  · have bv : M.MemberSubset β V := by
      intro x xb
      obtain ⟨y,yb,xy⟩ := lim.2.2 _ xb
      exact step.children (h.2.1 _ yb) x xy
    have vu := v.mem l hw d
    obtain ⟨q,fq,qv,g⟩ := step.compact Z hw fp pu
    obtain ⟨D,R,F,r⟩ := arc.earlier h.1 v (.inr vu)
    have good := arc.good r
    obtain ⟨Y,k⟩ := good.toBasis.hull (good.tr _ (bv _ kb)) qv qv
    obtain ⟨_,_,b,_,e⟩ := arc.read.mp r
    have cl := k.2.1.2.2.2
    obtain ⟨X,_,cx,sp,cut⟩ := base_extension hw v step k.1
      (b.closed hw v k.1 cl.1) ((e.closed hw good.well k.1).mp cl.2)
    have ux := full cx (sub_comp k.2.1.1 cut.left) (g.sub k.2.1.2.1 sp)
    refine h.2.2.1 _ vu ⟨bv,N,D,R,F,r,q,fq,qv,?_⟩
    intro H has
    exact fun x xb => k.2.2 _ has _ ((cut x).mpr ⟨ux _ (h.2.1 _ xb),bv _ xb⟩)
  obtainₛ r, add := ⟪p ∪ {κ}⟫
  have ru : M.MemberSubset r U :=
    fun z m => ((add _).mp m).elim (pu z) (fun e => e.symm ▸ ku)
  obtain ⟨δ,V,N,d,v,rv⟩ := (l.limit wo wg lg).compact hw
    (ZF.finite_insert_l (pairs Z) Z hw fp add) ru
  have pv : M.MemberSubset p V := fun z m => rv _ ((add _).mpr (.inl m))
  have uv := full ((v.floor hw).lift hw v (sub_id _) U)
    (v.tr hw _ (rv _ ((add _).mpr (.inr rfl)))) pv
  exact KP.mem_irrefl_d (ZF.modelsKP Z) _ (uv _ (v.mem l hw d))

end InfinitaryCombinatorics.Jensen.Morass
