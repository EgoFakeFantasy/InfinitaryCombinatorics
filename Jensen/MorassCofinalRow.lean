import MorassRankGaps

/-! # Realizing every comparison into a row of cofinal nodes

One and the same rank graph places the entire ordinary row. For each
comparison one full map works on the whole prescribed initial segment.
The gap bound is inherited for use at the next limit.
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

set_predicate ReadsBelow_d / readsBelow_m (S F i k g x f) in M :=
  ⟪∀ t ∈ x, ∀ z d, rd_entry0_sat_l(t,z,g) → Located_d(S,i,t,k,d) →
    ∃ c, rd_entry0_sat_l(z,c,F) ∧ rd_entry0_sat_l(d,c,f)⟫

set_predicate LiftsInto_d / liftsInto_m (G D S h j F) in M :=
  ⟪∀ i ∈ h, ∀ g x y k a b,
    Recorded_d(G,i,h,g) → rd_entry0_sat_l(x,y,g) →
    Located_d(S,i,x,k,a) → rd_entry0_sat_l(y,b,F) →
    ∃ f, Map_d(D,k,j,f) ∧ rd_entry0_sat_l(a,b,f) ∧ ReadsBelow_d(S,F,i,k,g,x,f) ∧
      GapsBelow_d(F,y,a,f)⟫

theoremₛ ThreadRanks.lifts (ranks : ThreadRanks Z G D h S u Q P T w F)
    (law : NodeLaws_d G h) (gaps : ComparisonGaps_d G D h S)
    (room : StraightRoom D h P) (a : Append_d D h E w A)
    (read : ∀ k f, Rd_entry_d k f A ↔ Gate_d D h P T w k f) :
    LiftsInto_d G E S h h F := by
  intro i ih g x y k v b m xy kv yb
  obtain ⟨q,q₀,qb⟩ := ranks.rank.2 _ _ yb
  have yu := (ranks.rank.1.fn.bound_l yb).1
  have s := ranks.line.recurrent law gaps yu q₀ ih ⟨g,m,xy⟩ kv
  obtain ⟨f,d,vb,_⟩ := ranks.num.straight_gate room s.1 qb
  exact ⟨f,⟨q₀.1.idx s.1,w,A,a.last,(read _ _).mpr d⟩,vb,
    ranks.through law yb qb q₀ ih m xy kv d vb,ranks.gaps yb qb s d vb⟩

theoremₛ ThreadLine.realize_with_gates (line : ThreadLine Z G D h S u Q)
    (base : Base Z ω κ) (lim : M.IsLimitOrdinal h) (hk : M.mem h κ)
    (uk : M.mem u κ) (s : M.SuccessorOf l h)
    (width : NarrowLevels_d D h κ) (st : Straighten_d D h)
    (law : NodeLaws_d G h) (sites : SplitSites_d G D h S)
    (gaps : ComparisonGaps_d G D h S) :
    ∃ E w A F P T, Append_d D h E w A ∧ Stage Z E l ∧ NarrowLevels_d E l κ ∧
      Straighten_d E l ∧ Inclusions_d E l ∧ ThreadRanks Z G D h S u Q P T w F ∧
      LiftsInto_d G E S h h F ∧ ∀ k f, Rd_entry_d k f A ↔ Gate_d D h P T w k f := by
  have ctx : Limit Z D h := ⟨line.toStage,lim⟩
  have jump := line.jumps law sites gaps
  have pause {q} (mq : M.mem q Q) := line.pauses law sites (ctx.straight_includes st) mq
  obtain ⟨P,T,w,_,sub,ext,wk,room⟩ := line.chain.recurrent_extension ctx base hk
    width st line.ordered (line.small uk) jump (fun _ b => pause b.1)
  obtain ⟨E,A,a,stage,narrow,t,inc,_,_,read⟩ := ext.preserve room st s width wk
  obtain ⟨F,ranks⟩ := line.rank ext.toNumbered sub
  exact ⟨E,w,A,F,P,T,a,stage,narrow,t,inc,ranks,ranks.lifts law gaps room a read,read⟩

theoremₛ ThreadLine.realize (line : ThreadLine Z G D h S u Q)
    (base : Base Z ω κ) (lim : M.IsLimitOrdinal h) (hk : M.mem h κ)
    (uk : M.mem u κ) (s : M.SuccessorOf l h)
    (width : NarrowLevels_d D h κ) (st : Straighten_d D h)
    (law : NodeLaws_d G h) (sites : SplitSites_d G D h S)
    (gaps : ComparisonGaps_d G D h S) :
    ∃ E w A F P T, Append_d D h E w A ∧ Stage Z E l ∧ NarrowLevels_d E l κ ∧
      Straighten_d E l ∧ Inclusions_d E l ∧ ThreadRanks Z G D h S u Q P T w F ∧
      LiftsInto_d G E S h h F := by
  obtain ⟨E,w,A,F,P,T,a,stage,narrow,t,inc,ranks,lift,_⟩ :=
    line.realize_with_gates base lim hk uk s width st law sites gaps
  exact ⟨E,w,A,F,P,T,a,stage,narrow,t,inc,ranks,lift⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate CofinalRow_d / cofinalRow_m () in M using I :=
  ⟪∀ ω κ D h G S u l, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) →
    Formula.satisfies_isLimitOrdinal_iff(h) → h ∈ κ → u ∈ κ →
    Formula.satisfies_isSuccessor_iff(l,h) → Diagram_d(D,h) →
    NarrowLevels_d(D,h,κ) → Straighten_d(D,h) →
    NodeLaws_d(G,h) → NodeLine_d(G,h,u) → Prepared_d(G,D,h,S) →
    SplitSites_d(G,D,h,S) → ComparisonGaps_d(G,D,h,S) →
    ∃ E w A F P Q T, Append_d(D,h,E,w,A) ∧ Diagram_d(E,l) ∧ NarrowLevels_d(E,l,κ) ∧
      Straighten_d(E,l) ∧ Inclusions_d(E,l) ∧ Threads_d(G,D,h,S,u,Q) ∧
      Formula.satisfies_subset_iff(Q,P) ∧ Enumeration_d(D,P,T,w) ∧
      ThreadRanks_d(G,D,h,S,u,T,w,F) ∧ LiftsInto_d(G,E,S,h,h,F)⟫

def cofinalRow : Sentence := ⟨cofinalRow_m,cofinalRow_m_freeClosed⟩

theoremₛ cofinalRow_models (H : M.Models ZFC) : M.SatisfiesSentence cofinalRow := by
  let Z := ZFC.models_zf_l H
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (cofinalRow_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ D h G S u l hw wk reg lim hk uk s d width st law nodes prep sites gaps
  obtain ⟨Q,b⟩ := threads_ex Z G D h S u
  have line : ThreadLine Z G D h S u Q := ⟨⟨lim.1,d⟩,prep,nodes,b⟩
  obtain ⟨E,w,A,F,P,T,a,stage,narrow,t,inc,r,lift⟩ :=
    line.realize ⟨H,hw,wk,reg⟩ lim hk uk s width st law sites gaps
  have n := r.num
  exact ⟨E,w,A,F,P,Q,T,a,stage.diag,narrow,t,inc,b,r.sub,
    ⟨n.fn,fun _ m => n.preimage m,fun _ _ _ m l => n.inj m l,
      fun _ _ _ _ m l => n.order m l⟩,r.rank,lift⟩

theoremₛ cofinalRow_derives : Derives ZFC cofinalRow :=
  of_models (.zf .extensionality) fun _ => cofinalRow_models

theoremₛ cofinalRow_in_L_derives : Derives ZF (inL cofinalRow) :=
  in_L _ fun _ h => cofinalRow_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.Morass
