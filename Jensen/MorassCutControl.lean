import MorassSpanOrder

/-! # Compressing a proper cut to a lower layer

Close the full seed under the cut, adding κ to the parameter so
the collapse fixes it. Minimality of the location bounds the trace.
The small-layer barrier puts the collapsed carrier below β. Thus
one finite parameter at a lower layer tests all heights at once.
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
set_predicate Controls_d / controlsMorass_m (ω A κ β B v p V m) in M using I :=
  ⟪Finite_d(ω,m) ∧ Incl_d(m,V) ∧ κ ∈ V ∧
    ∃ η ∈ β, ∃ N D R F, Layer_d(ω,η,V,N) ∧ Level_d(A,V,N,D,R,F) ∧
      ∀ a ∈ κ, Fix_d(D,F,κ,m,a) → Fix_d(B,v,κ,p,a)⟫

theoremₛ Spans_d.loss (h : Spans_d (pairs Z) ω U B v κ β) (kb : M.mem κ β) :
    Break_d (pairs Z) ω U B v β := by
  obtain ⟨p,fp,pu,span⟩ := h
  refine ⟨p,κ,fp,pu,kb,?_⟩
  rintro a ab sub ⟨Y,c,f⟩
  have ay := span Y ⟨sub_comp sub c.1,c.2⟩ _ ab
  exact KP.mem_irrefl_d (ZF.modelsKP Z) _ (f _ ab ay)

theoremₛ first_span_of_location (l : Location_d (pairs Z) ω A β U L B W E s)
    (kb : M.mem κ β) (gen : Generates_d (pairs Z) ω U B s κ p) :
    FirstSpan_d (pairs Z) ω A κ β U L B W E s := by
  refine ⟨l.1,l.2.1,?_,l.2.2.2.1,Generates_d.spans gen l.2.1,?_⟩
  · rintro V vu ⟨bv,N,D,R,F,g,span⟩
    exact l.2.2.1 V vu ⟨bv,N,D,R,F,g,span.loss kb⟩
  exact fun _ old h => l.2.2.2.2.2.exclude old (h.loss kb)

theoremₛ FirstSpan_d.bound (loc : FirstSpan_d (pairs Z) ω A κ β U L B W E s)
    (arc : Archive Z ω T A) (sm : SmallLimit_d (pairs Z) ω κ β) (wk : M.mem ω κ)
    (old : Earlier_d W s v) (fq : Finite_d (pairs Z) ω q)
    (h : Hull_d U B v κ q q Y) (ky : M.mem κ Y) :
    ∃ b, M.mem b β ∧ ∀ x, M.mem x β → M.mem x Y → M.mem x b := by
  apply Classical.byContradiction
  intro n
  have co : CofinalTrace_d β Y := by
    intro z zb
    apply Classical.byContradiction
    intro no
    obtain ⟨b,bb,zb'⟩ := sm.limit.2.2 _ zb
    refine n ⟨b,bb,?_⟩
    intro x xb xy
    rcases sm.2.1.compare_eq_l Z.1 xb zb with rfl|xz|zx
    · exact zb'
    · exact (sm.2.1.mem bb).transitive _ zb' _ xz
    exact (no ⟨x,xb,xy,zx⟩).elim
  obtain ⟨_,⟨τ,u⟩,base,_⟩ := arc.read.mp loc.1
  have full := sm.cover arc.hw u (base.closed arc.hw u h.1 h.2.1.2.2.2.1)
    h.1 co wk ky h.2.1.1
  exact loc.2.2.2.2.2 _ old ⟨q,fq,sub_comp h.2.1.2.1 h.1,fun _ c => sub_comp full (h.2.2 _ c)⟩

theoremₛ hull_control (arc : Archive Z ω T A)
    (loc : FirstSpan_d (pairs Z) ω A κ β U L B W E s)
    (sm : SmallLimit_d (pairs Z) ω κ β) (wk : M.mem ω κ)
    (old : Earlier_d W s v) (fq : Finite_d (pairs Z) ω q) (kq : M.mem κ q)
    (h : Hull_d U B v κ q q Y) :
    ∃ V m j, Mc_iso_d Y V j ∧ M.TransitiveSet V ∧ Copies_d j q m ∧
      Controls_d (pairs Z) ω A κ β B v q V m := by
  have ko := sm.2.1.mem sm.1
  have src := arc.good loc.1
  have seg := loc.2.2.2.1.trans old.1
  have cl := h.2.1.2.2.2
  obtain ⟨V,N,D,R,F,t,j,g,_,st,r⟩ := arc.collapse loc.1 seg h.1 cl.1 cl.2
  have dst := arc.good g
  have wx := sub_comp (ko.transitive _ wk) h.2.1.1
  have c : Chart Z ω U L Y V N j :=
    ⟨arc.hw,wx,h.1,src.tr,dst.tr,src.well,dst.well,r.sy.iso,r.order,r.pull⟩
  obtain ⟨_,⟨τ,u⟩,base,_⟩ := arc.read.mp loc.1
  obtain ⟨_,⟨η,l⟩,_⟩ := arc.read.mp g
  have ky := h.2.1.2.1 _ kq
  have kk := fix_visible_ordinal c ko ky h.2.1.1
  obtain ⟨b,bb,cap⟩ := loc.bound arc sm wk old fq h ky
  have low := sm.barrier u (base.closed arc.hw u h.1 cl.1) c wk ky h.2.1.1 l bb cap
  obtain ⟨m,cp⟩ := copy_ex Z c.iso h.2.1.2.1
  refine ⟨V,m,j,c.iso,c.vt,cp,cp.finite Z arc.hw c.iso fq,cp.right c.iso,c.tar kk,η,low,N,D,R,F,l,g,?_⟩
  intro a ak f
  have mir : Mirror Y V j B D v t := ⟨c.iso,r.base,r.sy.toMatch⟩
  have id' := fixes_transitive Z c.iso c.vt ko.transitive h.2.1.1
  have eq := mir.fixed Z cl.1 cl.2 dst.base.shut (dst.top.shut.mono st.1)
    id' (sub_id _) (fun _ x _ => x) (ko.transitive _ ak) cp
  exact eq.mpr (f.shrink st.1 (sub_id _))

theoremₛ cut_control (arc : Archive Z ω T A)
    (loc : FirstSpan_d (pairs Z) ω A κ β U L B W E s)
    (sm : SmallLimit_d (pairs Z) ω κ β) (wk : M.mem ω κ)
    (fp : Finite_d (pairs Z) ω p) (pu : M.MemberSubset p U)
    (old : Earlier_d W s v) :
    ∃ V m, Controls_d (pairs Z) ω A κ β B v p V m := by
  have kb := sm.1
  have src := arc.good loc.1
  have seg := loc.2.2.2.1.trans old.1
  obtainₛ q, add := ⟪p ∪ {κ}⟫
  have fq := ZF.finite_insert_l (pairs Z) Z arc.hw fp add
  have ku := loc.2.1 _ kb
  have qu : M.MemberSubset q U := fun x m =>
    ((add x).mp m).elim (pu _) (fun eq => eq.symm ▸ ku)
  obtain ⟨Y,h⟩ := (src.toBasis.cut seg.1).hull (src.tr _ ku) qu qu
  obtain ⟨V,m,_,_,_,_,fm,mv,kv,η,low,N,D,R,F,l,g,test⟩ :=
    hull_control arc loc sm wk old fq ((add _).mpr (.inr rfl)) h
  exact ⟨V,m,fm,mv,kv,η,low,N,D,R,F,l,g,fun a ak f =>
    (test a ak f).shrink (sub_id _) (fun x m => (add x).mpr (.inl m))⟩

end InfinitaryCombinatorics.Jensen.Morass
