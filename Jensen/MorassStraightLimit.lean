import MorassStraightAppend

/-! # A marked limit step preserving all straight maps

A nonempty well-ordered chain of marks has either no last element
or a greatest element. The resulting domain is respectively the
downward closure or the slides along that element. Both give the
same interface for continuing the recursion.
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

set_predicate GreatestMark_d / greatestMark_m (D Q q) in M :=
  ⟪q ∈ Q ∧ ∀ p ∈ Q, UnderPath_d(D,p,q)⟫

set_predicate LimitPaths_d / limitPaths_m (D h Q P) in M :=
  ⟪((¬ ∃ q, GreatestMark_d(D,Q,q)) ∧ Closure_d(D,h,Q,P)) ∨
    ∃ q, GreatestMark_d(D,Q,q) ∧ Slides_d(D,h,q,P)⟫

theoremₛ Chain_d.recurrent_extension (chain : Chain_d D h Q)
    (ctx : Limit Z D h) (base : Base Z ω κ) (hk : M.mem h κ)
    (width : NarrowLevels_d D h κ) (st : Straighten_d D h)
    (ord : OrderedMarks_d D Q) (size : Few_d (pairs Z) κ Q)
    (jump : RecurrentJumps_d D h Q) (pause : ∀ q, GreatestMark_d D Q q → Pauses_d D h q) :
    ∃ P T w, LimitPaths_d D h Q P ∧ M.MemberSubset Q P ∧ Extension Z D h P T w ∧
      M.mem w κ ∧ StraightRoom D h P := by
  by_cases last : ∃ q, GreatestMark_d D Q q
  · obtain ⟨q,b⟩ := last
    have inc := ctx.straight_includes st
    obtain ⟨P,T,w,slides,sub,ext,wk⟩ :=
      chain.last_recurrent ctx base hk width inc st ord jump.marks b.1 b.2 (pause _ b)
    exact ⟨P,T,w,.inr ⟨q,b,slides⟩,sub,ext,wk,
      slides.recurrent_room ctx chain ord jump inc st sub b.1 (pause _ b)⟩
  have more (p) (mp : M.mem p Q) : ∃ q, M.mem q Q ∧ Below_d D p q := by
    apply Classical.byContradiction
    intro n
    refine last ⟨p,mp,?_⟩
    intro q mq
    rcases chain.2.2 q mq p mp with eq|l|l
    · exact .inl eq
    · exact .inr l
    exact (n ⟨q,mq,l⟩).elim
  obtain ⟨P,T,w,c,s⟩ := chain.open_recurrent ctx base hk width st ord size jump more
  exact ⟨P,T,w,.inl ⟨last,c⟩,s⟩

theoremₛ Chain_d.limit_extension (chain : Chain_d D h Q)
    (ctx : Limit Z D h) (base : Base Z ω κ) (hk : M.mem h κ)
    (width : NarrowLevels_d D h κ) (st : Straighten_d D h)
    (ord : OrderedMarks_d D Q) (size : Few_d (pairs Z) κ Q)
    (jump : StableJumps_d D h Q) (pause : ∀ q, GreatestMark_d D Q q → Pauses_d D h q) :
    ∃ P T w, LimitPaths_d D h Q P ∧ M.MemberSubset Q P ∧ Extension Z D h P T w ∧
      M.mem w κ ∧ StraightRoom D h P :=
  chain.recurrent_extension ctx base hk width st ord size (jump.recurrent ctx chain) pause

variable (I : kpair_convention_l.Interpretation M) in
set_predicate StraightLimit_d / straightLimit_m () in M using I :=
  ⟪∀ ω κ D h Q l, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) →
    Formula.satisfies_isLimitOrdinal_iff(h) → h ∈ κ →
    Formula.satisfies_isSuccessor_iff(l,h) → Diagram_d(D,h) →
    NarrowLevels_d(D,h,κ) → Straighten_d(D,h) →
    Chain_d(D,h,Q) → OrderedMarks_d(D,Q) → Few_d(κ,Q) →
    StableJumps_d(D,h,Q) → (∀ q, GreatestMark_d(D,Q,q) → Pauses_d(D,h,q)) →
    ∃ E w A P T, Append_d(D,h,E,w,A) ∧ Diagram_d(E,l) ∧ NarrowLevels_d(E,l,κ) ∧
      Straighten_d(E,l) ∧ Inclusions_d(E,l) ∧ LimitPaths_d(D,h,Q,P) ∧
      Formula.satisfies_subset_iff(Q,P) ∧ Enumeration_d(D,P,T,w) ∧
      Carries_d(D,P,T,A) ∧ (∀ i f, rd_entry0_sat_l(i,f,A) ↔ Gate_d(D,h,P,T,w,i,f))⟫

def straightLimit : Sentence := ⟨straightLimit_m,straightLimit_m_freeClosed⟩

theoremₛ straightLimit_models (H : M.Models ZFC) : M.SatisfiesSentence straightLimit := by
  let Z := ZFC.models_zf_l H
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (straightLimit_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ D h Q l hw wk reg lim hk s d width st chain ord size jump pause
  obtain ⟨P,T,w,paths,sub,ext,small,room⟩ := chain.limit_extension
    ⟨⟨lim.1,d⟩,lim⟩ ⟨H,hw,wk,reg⟩ hk width st ord size jump pause
  obtain ⟨E,A,a,stage,narrow,t,inc,r⟩ := ext.preserve room st s width small
  exact ⟨E,w,A,P,T,a,stage.diag,narrow,t,inc,paths,sub,r⟩

theoremₛ straightLimit_derives : Derives ZFC straightLimit :=
  of_models (.zf .extensionality) fun _ => straightLimit_models

theoremₛ straightLimit_in_L_derives : Derives ZF (inL straightLimit) :=
  in_L _ fun _ h => straightLimit_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.Morass
