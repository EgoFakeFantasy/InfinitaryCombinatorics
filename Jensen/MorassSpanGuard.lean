import MorassFirstSpan

/-! # Recognizing first coverage from active predecessors

The base of a higher carrier already executes any lower schedule.
A nonempty cut with no earlier coverage therefore excludes all lower
carriers. To exclude a projected cut it suffices to miss one ordinal
of the projected endpoint.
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

theoremₛ span_from_below (H : Hierarchy Z ω A) (hw : M.IsOmega ω)
    (l : Level_d A U L B W E) (ku : M.MemberSubset κ U)
    (vu : M.mem V U) (small : SpanCarrier_d (pairs Z) ω A κ β V)
    (seg : Seg_d W E s) : Spans_d (pairs Z) ω U B s κ β := by
  obtain ⟨_,N,D,R,F,g,q,fin,qv,get⟩ := small
  have good := H.good l
  obtainₛ p, add := ⟪q ∪ {V}⟫
  have pu : M.MemberSubset p U := fun x m =>
    ((add x).mp m).elim (sub_comp qv (good.tr _ vu) x) (fun eq => eq.symm ▸ vu)
  obtain ⟨X,h⟩ := (good.toBasis.cut seg.1).hull ku pu pu
  have vx := h.2.1.2.1 _ ((add _).mpr (.inr rfl))
  have qx : M.MemberSubset q X := fun x m => h.2.1.2.1 _ ((add x).mpr (.inl m))
  have step := H.down g l vu h.1 h.2.1.2.2.2.1 vx
  have bx := get X ⟨h.2.1.1,qx,qx,step⟩
  exact ⟨p,ZF.finite_insert_l (pairs Z) Z hw fin add,pu,
    fun _ c => sub_comp bx (h.2.2 _ c)⟩

theoremₛ first_span_iff_prior (H : Hierarchy Z ω A)
    (l : Level_d A U L B W E) (bu : M.MemberSubset β U)
    (seg : Seg_d W E s) (gen : Generates_d (pairs Z) ω U B s κ p)
    (ne : ∃ e, M.mem e s) :
    FirstSpan_d (pairs Z) ω A κ β U L B W E s ↔ BeforeSpan_d (pairs Z) ω U B W s κ β := by
  refine ⟨fun h => h.2.2.2.2.2,fun prior =>
    ⟨l,bu,?_,seg,Generates_d.spans gen bu,prior⟩⟩
  intro V vu ex
  obtain ⟨e,es⟩ := ne
  obtain ⟨r,pred⟩ := pred_ex Z W s e
  have old := pred.earlier ((H.good l).ord.sub seg.1) es
  exact prior r old (span_from_below H (H.good l).hw l gen.2.2.1.1 vu ex (seg.trans old.1))

set_predicate ActivePred_d / activePredMorass_m (W s X v) in M :=
  ⟪∃ e ∈ s, On_d(e,X) ∧ Pred_d(W,s,e,v)⟫

theoremₛ ActivePred_d.earlier (h : ActivePred_d W s X v) (o : Order W s) :
    Earlier_d W s v := by
  obtain ⟨_,m,_,p⟩ := h
  exact p.earlier o m

theoremₛ ActivePred_d.mono (h : ActivePred_d W s X v) (xy : M.MemberSubset X Y) :
    ActivePred_d W s Y v := by
  obtain ⟨e,m,a,p⟩ := h
  exact ⟨e,m,a.mono xy,p⟩

theoremₛ pull_active_pred (Z : M.Models ZF) (sy : Sync X V j W s R t)
    (old : Earlier_d R t v) : ∃ r, ActivePred_d W s X r ∧ Projects j W s R t r v := by
  obtain ⟨f,ft,p⟩ := old.pred Z sy.dst
  obtain ⟨e,es,k⟩ := sy.pull f ft
  obtain ⟨r,u⟩ := pred_ex Z W s e
  exact ⟨r,⟨e,es,k.left sy.iso,u⟩,sy.pull_pred es ft k u p⟩

theoremₛ ActivePred_d.project (h : ActivePred_d W s Y r)
    (Z : M.Models ZF) (sy : Sync X V j W s R t) (cp : Copies_d j Y Q) :
    ∃ v, ActivePred_d R t Q v ∧ Projects j W s R t r v := by
  obtain ⟨e,es,a,p⟩ := h
  obtain ⟨f,ft,k⟩ := sy.push _ es (a.mono (cp.left sy.iso))
  obtain ⟨v,g⟩ := pred_ex Z R t f
  exact ⟨v,⟨f,ft,(k.on_iff sy.iso cp).mp a,g⟩,sy.pull_pred es ft k p g⟩

set_predicate Caps_d / capsMorass_m (β X Y) in M :=
  ⟪∃ b ∈ β, b ∈ X ∧ ∀ z ∈ β, z ∈ Y → z ∈ b⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate SpanGuard_d / spanGuard_m (ω U B W s κ β X) in M using I :=
  ⟪∀ v, ActivePred_d(W,s,X,v) →
    ∀ q, Finite_d(ω,q) → Incl_d(q,X) → κ ∈ q →
    ∀ Y, Hull_d(U,B,v,κ,q,q,Y) → Caps_d(β,X,Y)⟫

end InfinitaryCombinatorics.Jensen.Morass
