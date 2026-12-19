import MorassSpanGuard

/-! # Projecting a first covering position

An active predecessor in the large schedule corresponds to each
proper cut below. A bound in the original hull projects to a point
missed by that cut.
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

theoremₛ SpanGuard_d.prior (guard : SpanGuard_d (pairs Z) ω U B W s κ β X)
    (cc : Condensed Z ω U B W s κ p X i V D R t m j)
    (ku : M.MemberSubset κ U) (kx : M.mem κ X)
    (tr : OrdinalTrace_d j V β δ) : BeforeSpan_d (pairs Z) ω V D R t i δ := by
  intro v old span
  obtain ⟨r,a,pr⟩ := pull_active_pred Z cc.sy old
  obtain ⟨n,fin,nv,get⟩ := span
  obtain ⟨q,cp⟩ := copy_back Z cc.sy.iso nv
  have qx := cp.left cc.sy.iso
  obtainₛ w, add := ⟪q ∪ {κ}⟫
  have fw := ZF.finite_insert_l (pairs Z) Z cc.src.hw
    (cp.finite_back Z cc.src.hw cc.sy.iso fin) add
  have wx : M.MemberSubset w X := fun z h =>
    ((add _).mp h).elim (qx z) (fun e => e.symm ▸ kx)
  have cut := cc.src.cut pr.src.1
  have wu := sub_comp wx cc.hull.1
  obtain ⟨Y,g⟩ := cut.hull ku wu wu
  obtain ⟨b,bb,bx,cap⟩ := guard r a w fw wx ((add _).mpr (.inr rfl)) _ g
  obtain ⟨d,dd,e⟩ := tr.forward cc.sy.iso bb bx
  have qu := sub_comp qx cc.hull.1
  obtain ⟨T,h⟩ := cut.hull (sub_comp cc.db ku) qu qu
  have tx := h.2.2 X ⟨cc.hull.2.1.1,qx,qx,cc.hull.2.1.2.2.2.1,
    cc.hull.2.1.2.2.2.2.mono pr.src.1⟩
  have qy : M.MemberSubset q Y := fun z u => g.2.1.2.1 _ ((add z).mpr (.inl u))
  have ty := h.2.2 Y ⟨sub_comp cc.db g.2.1.1,qy,qy,g.2.1.2.2.2⟩
  obtain ⟨P,c,k⟩ := (cc.mirror pr).copy_hull Z cc.id.copy cp cp h tx
    cc.dst.base.shut (cc.dst.top.shut.mono pr.dst.1)
  have bt := (c.at_edge cc.sy.iso e).mpr (get P k.2.1 _ dd)
  exact KP.mem_irrefl_d (ZF.modelsKP Z) _ (cap _ bb (ty _ bt))

set_predicate Started_d / startedMorass_m (s X) in M :=
  ⟪∃ e ∈ s, On_d(e,X)⟫

theoremₛ Started_d.image (start : Started_d s X) (sy : Sync X V j W s R t) :
    ∃ a, M.mem a t := by
  obtain ⟨e,es,a⟩ := start
  obtain ⟨f,ft,_⟩ := sy.push e es a
  exact ⟨f,ft⟩

theoremₛ SpanGuard_d.recognize (guard : SpanGuard_d (pairs Z) ω U B W s κ β X)
    (H : Hierarchy Z ω A) (cc : Condensed Z ω U B W s κ p X i V D R t m j)
    (ku : M.MemberSubset κ U) (kx : M.mem κ X)
    (tr : OrdinalTrace_d j V β δ) (start : Started_d s X)
    (l : Level_d A V N D R F) (seg : Seg_d R F t)
    (gen : Generates_d (pairs Z) ω V D t i m) :
    FirstSpan_d (pairs Z) ω A i δ V N D R F t :=
  (first_span_iff_prior H l tr.1 seg gen (start.image cc.sy)).mpr (guard.prior cc ku kx tr)

theoremₛ project_span (H : Hierarchy Z ω A)
    (h : FirstSpan_d (pairs Z) ω A κ β U L B W E s)
    (std : Standard_d (pairs Z) ω U L B s κ p)
    (o : M.IsOrdinal β) (kb : M.mem κ β) (ik : M.mem i κ) (il : M.IsLimitOrdinal i)
    (k : Hull_d U B s i p p X) (kx : M.mem κ X) (f : Fix_d B s κ p i)
    (start : Started_d s X) (guard : SpanGuard_d (pairs Z) ω U B W s κ β X) :
    ∃ V N D R F t m j δ, FirstSpan_d (pairs Z) ω A i δ V N D R F t ∧
      Standard_d (pairs Z) ω V N D t i m ∧ OrdinalTrace_d j V β δ ∧ M.mem i δ ∧
      M.IsOrdinal δ ∧ Condensed Z ω U B W s κ p X i V D R t m j ∧
      Reduct X V j L B W s N D R t := by
  have cl := k.2.1.2.2.2
  obtain ⟨V,N,D,R,F,t,j,l,_,seg,r⟩ := H.collapse h.1 h.2.2.2.1 k.1 cl.1 cl.2
  obtain ⟨m,cp⟩ := copy_ex Z r.sy.iso k.2.1.2.1
  have dst := H.good l
  have cc : Condensed Z ω U B W s κ p X i V D R t m j :=
    ⟨(H.good h.1).toBasis.cut h.2.2.2.1.1,dst.toBasis.cut seg.1,il,
      (o.mem kb).transitive _ ik,k,k.fix_iff.mp f,r.sy,r.base,dst.tr,cp⟩
  obtain ⟨δ,od,tr⟩ := ordinal_trace Z r.sy.iso dst.tr o
  have gen := cc.standard r.order (sub_id _) std
  have first := guard.recognize H cc std.1.2.2.1.1 kx tr start l seg gen.1
  exact ⟨V,N,D,R,F,t,m,j,δ,first,gen,tr,(tr.2 _ _ (cc.mark kx)).mp kb,od,cc,r⟩

end InfinitaryCombinatorics.Jensen.Morass
