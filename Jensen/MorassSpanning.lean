import MorassCofinalSeed

/-! # First coverage over a prescribed seed

For a morass point the seed is the height κ, even when κ is
not an external cardinal. Minimize first the carrier, then the
schedule cut, making a finite extension of κ cover all of β.
The two internal minima follow the method of FineLocation.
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

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Spans_d / spansMorass_m (ω U B s κ β) in M using I :=
  ⟪∃ p, Finite_d(ω,p) ∧ Incl_d(p,U) ∧
    ∀ Y, Contains_d(B,s,κ,p,p,Y) → Incl_d(β,Y)⟫

set_predicate SpanCarrier_d / spanCarrier_m (ω A κ β U) in M using I :=
  ⟪Incl_d(β,U) ∧ ∃ L B W E, Level_d(A,U,L,B,W,E) ∧ Spans_d(ω,U,B,E,κ,β)⟫

set_predicate BelowSpan_d / belowSpan_m (ω A κ β U) in M using I :=
  ⟪∀ V ∈ U, ¬ SpanCarrier_d(ω,A,κ,β,V)⟫

set_predicate BeforeSpan_d / beforeSpan_m (ω U B W s κ β) in M using I :=
  ⟪∀ v, Earlier_d(W,s,v) → ¬ Spans_d(ω,U,B,v,κ,β)⟫

set_predicate FirstSpan_d / firstSpan_m (ω A κ β U L B W E s) in M using I :=
  ⟪Level_d(A,U,L,B,W,E) ∧ Incl_d(β,U) ∧ BelowSpan_d(ω,A,κ,β,U) ∧
    Seg_d(W,E,s) ∧ Spans_d(ω,U,B,s,κ,β) ∧ BeforeSpan_d(ω,U,B,W,s,κ,β)⟫

end

theoremₛ Spans_d.mono (h : Spans_d (pairs Z) ω U B s κ β)
    (st : M.MemberSubset s t) : Spans_d (pairs Z) ω U B t κ β := by
  obtain ⟨p,fp,pu,get⟩ := h
  exact ⟨p,fp,pu,fun Y c => get Y ⟨c.1,c.2.1,c.2.2.1,c.2.2.2.1,c.2.2.2.2.mono st⟩⟩

theoremₛ FirstSpan_d.carrier (h : FirstSpan_d (pairs Z) ω A κ β U L B W E s) :
    SpanCarrier_d (pairs Z) ω A κ β U :=
  ⟨h.2.1,L,B,W,E,h.1,h.2.2.2.2.1.mono h.2.2.2.1.1⟩

theoremₛ span_cut_min (Z : M.Models ZF) (ord : Order W E)
    (bad : Spans_d (pairs Z) ω U B E κ β) :
    ∃ s, Seg_d W E s ∧ Spans_d (pairs Z) ω U B s κ β ∧ BeforeSpan_d (pairs Z) ω U B W s κ β := by
  let I := pairs Z
  obtainₛ D, read := ⟪e ∈ E | ∃ r, Pred_d(W,E,e,r) ∧ Spans_d(ω,U,B,r,κ,β)⟫ using I
  classical
  by_cases ex : ∃ e, M.mem e D
  · obtain ⟨e,ed,min⟩ := ord.least D (fun x hx => ((read x).mp hx).1) ex
    obtain ⟨ee,s,g,br⟩ := (read e).mp ed
    have seg := (g.earlier ord ee).1
    refine ⟨s,seg,br,?_⟩
    intro t old
    intro loss
    obtain ⟨f,fs,k⟩ := old.pred Z (ord.sub seg.1)
    obtain ⟨fe,lt⟩ := (g f).mp fs
    have ft : Pred_d W E f t := by
      intro x
      rw [k x]
      exact ⟨fun a => ⟨seg.1 _ a.1,a.2⟩,fun a => ⟨seg.2 f fs x a.1 a.2,a.2⟩⟩
    rcases min f ((read f).mpr ⟨fe,t,ft,loss⟩) with eq|ef
    · subst f; exact ord.irr _ ee lt
    exact ord.asymm fe ee lt ef
  refine ⟨E,Seg_d.refl _ _,bad,?_⟩
  intro t old
  intro loss
  obtain ⟨f,fe,k⟩ := old.pred Z ord
  exact ex ⟨f,(read f).mpr ⟨fe,t,k,loss⟩⟩

/-- Minimize over the carrier coordinates of the recorded relation. No well-foundedness
of the model's external membership relation is needed. -/
theoremₛ span_level_min (Z : M.Models ZF) (ex : SpanCarrier_d (pairs Z) ω A κ β U) :
    ∃ V, SpanCarrier_d (pairs Z) ω A κ β V ∧ BelowSpan_d (pairs Z) ω A κ β V := by
  let I := pairs Z
  obtainₛ S, u := ⟪⋃A⟫
  obtainₛ T, v := ⟪⋃S⟫
  obtainₛ D, read := ⟪V ∈ T | SpanCarrier_d(ω,A,κ,β,V)⟫ using I
  have mem {V} (g : SpanCarrier_d I ω A κ β V) : M.mem V D := by
    refine (read V).mpr ⟨?_,g⟩
    obtain ⟨_,_,_,_,_,⟨_,_,e,_⟩,_⟩ := g
    exact (rd_entry_bound_l u v e).1
  obtain ⟨V,vd,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨U,mem ex⟩
  exact ⟨V,((read V).mp vd).2,fun Y yv h => min _ (mem h) yv⟩

theoremₛ first_span (H : Hierarchy Z ω A) (ex : SpanCarrier_d (pairs Z) ω A κ β T) :
    ∃ U L B W E s, FirstSpan_d (pairs Z) ω A κ β U L B W E s := by
  obtain ⟨U,⟨bu,L,B,W,E,l,cover⟩,low⟩ := span_level_min Z ex
  obtain ⟨s,cut,span,prior⟩ := span_cut_min Z (H.good l).ord cover
  exact ⟨U,L,B,W,E,s,l,bu,low,cut,span,prior⟩

theoremₛ FirstSpan_d.unique (H : Hierarchy Z ω A)
    (h : FirstSpan_d (pairs Z) ω A κ β U L B W E s)
    (k : FirstSpan_d (pairs Z) ω A κ β V N D R F t) :
    U = V ∧ L = N ∧ B = D ∧ W = R ∧ E = F ∧ s = t := by
  rcases H.cmp h.1 k.1 with eq|uv|vu
  · subst V
    obtain ⟨rfl,rfl,rfl,rfl⟩ := H.unique h.1 k.1
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
    have a := h.2.2.2.1
    have c := k.2.2.2.1
    rcases a.compare (H.good h.1).ord c with st|ts
    · exact (earlier_or_eq Z (a.between c.1 st)).resolve_left
        (fun old => k.2.2.2.2.2 _ old h.2.2.2.2.1)
    · exact ((earlier_or_eq Z (c.between a.1 ts)).resolve_left
        (fun old => h.2.2.2.2.2 _ old k.2.2.2.2.1)).symm
  · exact (k.2.2.1 U uv h.carrier).elim
  · exact (h.2.2.1 V vu k.carrier).elim

end InfinitaryCombinatorics.Jensen.Morass
