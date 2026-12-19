import MorassSlideRoom

/-! # Appending a narrow row when the marked chain has a last element

The marked part uses the stable well-order. Continue above its maximum by
straight arrows. Pauses supply room without demanding a still larger mark
or a size bound on the set of marks.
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

theoremₛ Chain_d.last_recurrent (chain : Chain_d D h Q)
    (ctx : Limit Z D h) (base : Base Z ω κ) (hk : M.mem h κ)
    (width : NarrowLevels_d D h κ) (inc : Inclusions_d D h) (st : Straighten_d D h)
    (ord : OrderedMarks_d D Q) (stable : RecurrentMarks_d D h Q)
    (mq : M.mem q Q) (last : ∀ p, M.mem p Q → UnderPath_d D p q)
    (pauses : Pauses_d D h q) :
    ∃ P T w, Slides_d D h q P ∧ M.MemberSubset Q P ∧
      Extension Z D h P T w ∧ M.mem w κ := by
  obtain ⟨W,c⟩ := closure_ex Z D h Q
  have old := c.recurrent_line ctx chain ord stable
  obtain ⟨P,slides⟩ := slides_ex Z D h q
  have line := slides.line old (c.sub chain _ mq) st
  obtain ⟨T,w,b⟩ := line.enumerate
  have hq := chain.2.1 _ mq
  have size := slides.small ctx hq st base hk width
  have room := slides.room ctx hq st inc pauses
  have qp := slides.contains ctx hq
  refine ⟨P,T,w,slides,?_,⟨b,room⟩,b.small_width base hk width size
    (fun _ e => e) (fun p e => ⟨p,e,.inl rfl⟩)⟩
  intro p mp
  rcases last p mp with rfl|l
  · exact qp
  exact line.closed qp (chain.2.1 _ mp) l

theoremₛ Chain_d.last_extension (chain : Chain_d D h Q)
    (ctx : Limit Z D h) (base : Base Z ω κ) (hk : M.mem h κ)
    (width : NarrowLevels_d D h κ) (inc : Inclusions_d D h) (st : Straighten_d D h)
    (ord : OrderedMarks_d D Q) (stable : StableMarks_d D h Q)
    (mq : M.mem q Q) (last : ∀ p, M.mem p Q → UnderPath_d D p q)
    (pauses : Pauses_d D h q) :
    ∃ P T w, Slides_d D h q P ∧ M.MemberSubset Q P ∧
      Extension Z D h P T w ∧ M.mem w κ :=
  chain.last_recurrent ctx base hk width inc st ord (stable.recurrent ctx chain) mq last pauses

theoremₛ Extension.append (ext : Extension Z D h P T w)
    (width : NarrowLevels_d D h κ) (wk : M.mem w κ) (s : M.SuccessorOf l h) :
    ∃ E A, Append_d D h E w A ∧ Stage Z E l ∧ NarrowLevels_d E l κ ∧
      Enumeration_d D P T w ∧ Carries_d D P T A ∧
      ∀ i f, Rd_entry_d i f A ↔ Gate_d D h P T w i f := by
  obtain ⟨A,row,read⟩ := ext.build
  obtain ⟨E,a⟩ := append_row Z D h w A
  refine ⟨E,A,a,a.stage ext.toStage row s,?_,
    ⟨ext.fn,fun _ m => ext.preimage m,fun _ _ _ m n => ext.inj m n,
      fun _ _ _ _ m n => ext.order m n⟩,ext.carries read,read⟩
  intro j jl u B d
  rcases pred_cases Z s jl with rfl|jh
  · exact ((a.2 _ _).mp d).1.symm ▸ wk
  exact width _ jh _ _ ((a.1 _ jh _ _).mp d)

variable (I : kpair_convention_l.Interpretation M) in
set_predicate LastMark_d / lastMark_m () in M using I :=
  ⟪∀ ω κ D h Q q l, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) →
    Formula.satisfies_isLimitOrdinal_iff(h) → h ∈ κ →
    Formula.satisfies_isSuccessor_iff(l,h) → Diagram_d(D,h) →
    NarrowLevels_d(D,h,κ) → Inclusions_d(D,h) → Straighten_d(D,h) →
    Chain_d(D,h,Q) → OrderedMarks_d(D,Q) → StableMarks_d(D,h,Q) →
    q ∈ Q → (∀ p ∈ Q, UnderPath_d(D,p,q)) → Pauses_d(D,h,q) →
    ∃ E w A P T, Append_d(D,h,E,w,A) ∧ Diagram_d(E,l) ∧ NarrowLevels_d(E,l,κ) ∧
      Slides_d(D,h,q,P) ∧ Formula.satisfies_subset_iff(Q,P) ∧
      Enumeration_d(D,P,T,w) ∧ Carries_d(D,P,T,A)⟫

def lastMark : Sentence := ⟨lastMark_m,lastMark_m_freeClosed⟩

theoremₛ lastMark_models (H : M.Models ZFC) : M.SatisfiesSentence lastMark := by
  let Z := ZFC.models_zf_l H
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (lastMark_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ D h Q q l hw wk reg lim hk s d width inc st chain ord stable mq last pauses
  obtain ⟨P,T,w,slides,sub,ext,small⟩ := chain.last_extension
    ⟨⟨lim.1,d⟩,lim⟩ ⟨H,hw,wk,reg⟩ hk width inc st ord stable mq last pauses
  obtain ⟨E,A,a,stage,narrow,en,carries,_⟩ := ext.append width small s
  exact ⟨E,w,A,P,T,a,stage.diag,narrow,slides,sub,en,carries⟩

theoremₛ lastMark_derives : Derives ZFC lastMark :=
  of_models (.zf .extensionality) fun _ => lastMark_models

theoremₛ lastMark_in_L_derives : Derives ZF (inL lastMark) :=
  in_L _ fun _ h => lastMark_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.Morass
