import MorassFilteredCharts

/-! # One narrow system of marked initial segments in L

D records the marked coordinates, R the retained terminal charts.
The maps are the normalized closed segments, defined by the canonical
readings. This system has no successor-fork or full-domain requirement.
Those belong to the simplified diagram, not to its marked segments.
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

set_predicate MarkRows_d / markRows_m (κ D) in M :=
  ⟪(∀ i x, rd_entry0_sat_l(i,x,D) → i ∈ κ ∧ ∀ z ∈ x, rd_entry0_sat_l(i,z,D)) ∧
    ∀ i ∈ κ, ∃ d ∈ κ, ∀ x, rd_entry0_sat_l(i,x,D) → x ∈ d⟫

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate SegmentLaws_d / segmentLaws_m (ω) in M using I :=
  ⟪(∀ i x j y f g z, Segment_d(ω,i,x,j,y,f) → Segment_d(ω,i,z,j,y,g) →
      Same_d(x,z) ∧ Same_d(f,g)) ∧
    (∀ i x j y f a b, Segment_d(ω,i,x,j,y,f) → rd_entry0_sat_l(a,b,f) →
      ∃ g, Segment_d(ω,i,a,j,b,g) ∧ ∀ s t, rd_entry0_sat_l(s,t,g) → rd_entry0_sat_l(s,t,f)) ∧
    (∀ i x j y k z f g, Incl_d(i,j) → Segment_d(ω,i,x,j,y,f) → Segment_d(ω,j,y,k,z,g) →
      ∃ h, Segment_d(ω,i,x,k,z,h) ∧ Product_d(f,g,h)) ∧
    ∀ i x j y k z f g, Incl_d(i,j) → Segment_d(ω,i,x,k,z,f) → Segment_d(ω,j,y,k,z,g) →
      ∃ h, Segment_d(ω,i,x,j,y,h) ∧ Product_d(h,g,f)⟫

set_predicate SegmentCoverage_d / segmentCoverage_m (ω κ θ D) in M using I :=
  ⟪(∀ t ∈ θ, Frequent_d(ω,D,κ,t)) ∧
    (∀ j y, rd_entry0_sat_l(j,y,D) → ∀ z ∈ y, Frequent_d(ω,D,j,z)) ∧
    ∀ j y, Formula.satisfies_isOrdinal_iff(j) → Frequent_d(ω,D,j,y) →
      ∀ l ∈ j, ∀ b ∈ y, ∃ i ∈ j, l ∈ i ∧
        ∃ x f, rd_entry0_sat_l(i,x,D) ∧ Segment_d(ω,i,x,j,y,f) ∧
          ∃ a ∈ x, rd_entry0_sat_l(a,b,f)⟫

set_predicate SegmentCharts_d / segmentCharts_m (ω κ θ D R) in M using I :=
  ⟪OrdinalFamily_d(κ,θ,R) ∧
    (∀ i F, rd_entry0_sat_l(i,F,R) → TraceRead_d(ω,κ,i,F) ∧
      ∀ x t, rd_entry0_sat_l(x,t,F) → rd_entry0_sat_l(i,x,D)) ∧
    ∀ i F j H x y t, rd_entry0_sat_l(i,F,R) → rd_entry0_sat_l(j,H,R) → i ∈ j →
      rd_entry0_sat_l(x,t,F) → rd_entry0_sat_l(y,t,H) →
        ∃ f, Segment_d(ω,i,x,j,y,f) ∧ Product_d(f,H,F)⟫

set_predicate SegmentSystem_d / segmentSystem_m (ω κ θ D R) in M using I :=
  ⟪MarkRows_d(κ,D) ∧ SegmentLaws_d(ω) ∧ SegmentCoverage_d(ω,κ,θ,D) ∧
    SegmentCharts_d(ω,κ,θ,D,R)⟫

set_predicate Segments_d / segments_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    ∃ Q D R, OrdinalFamily_d(κ,θ,Q) ∧ Kept_d(D,Q,R) ∧ Retains_d(κ,θ,Q,R) ∧
      SegmentSystem_d(ω,κ,θ,D,R)⟫

end

def segments : Sentence := ⟨segments_m,segments_m_freeClosed⟩

theoremₛ segment_laws (Z : M.Models ZF) (hw : M.IsOmega ω) : SegmentLaws_d (pairs Z) ω :=
  ⟨fun _ _ _ _ _ _ _ p q => p.unique q hw,
    fun _ _ _ _ _ _ _ p e => p.cut e,
    fun _ _ _ _ _ _ _ _ sub p q => p.compose q hw sub,
    fun _ _ _ _ _ _ _ _ sub p q => p.cancel q hw sub⟩

theoremₛ Marking.system (ctx : Marking Z ω κ θ Q D) (keep : Kept_d D Q R)
    (bound : ∀ i, M.mem i κ → ∃ d, M.mem d κ ∧ ∀ F, Rd_entry_d i F Q →
      ∀ x t, Rd_entry_d x t F → M.mem x d) : SegmentSystem_d (pairs Z) ω κ θ D R := by
  refine ⟨⟨?_,?_⟩,segment_laws Z ctx.base.hw,
    ⟨fun _ bt => ctx.top_frequent bt,fun _ _ m => (ctx.marks.viable _ _ m).2,
      fun _ _ o r _ e _ b => r.cover ctx.base.hw o e b⟩,
    ctx.subfamily keep,?_,fun _ _ _ _ _ _ _ m n h e d => ctx.transports keep m n h e d⟩
  · intro i x m
    obtain ⟨_,p⟩ := (ctx.marks.viable _ _ m).1
    exact ⟨(p.bounds ctx.family ctx.base.ord).1,
      fun _ h => ctx.marks.downward ctx.base.ord ctx.family m h⟩
  · intro i ik
    obtain ⟨d,dk,b⟩ := bound i ik
    refine ⟨d,dk,?_⟩
    intro x m
    obtain ⟨_,_,n,e⟩ := (ctx.marks.viable _ _ m).1
    exact b _ n _ _ e
  intro i F m
  obtain ⟨n,d⟩ := (keep i F).mp m
  exact ⟨ctx.reads i F n,d⟩

theoremₛ segments_models (H : M.Models ZFL) : M.SatisfiesSentence segments := by
  let Z := lZF H
  rw [Structure.satisfiesSentence_iff]
  intro f
  let ρ : Env M 0 := ⟨Fin.elim0,f⟩
  have rows := (canonicalCharts_sat_l (pairs Z) Z.1 ρ).mp
    ((Structure.satisfiesSentence_iff _ _).mp (canonicalCharts_models H) f)
  apply (segments_sat_l (pairs Z) Z.1 ρ).mpr
  intro ω κ θ hw wk reg ht
  obtain ⟨Q,q,_,read,_,_,_,b⟩ := rows ω κ θ hw wk reg ht
  have base : Base Z ω κ := ⟨js_zfc_l Z (H.2 _ .constructible),hw,wk,reg⟩
  obtain ⟨D,d⟩ := max_marks Z base.ord q ω
  obtain ⟨R,r⟩ := keep_charts Z D Q
  have ctx : Marking Z ω κ θ Q D := ⟨base,ht.1,q,read,d⟩
  exact ⟨Q,D,R,q,r,ctx.keeps r,ctx.system r b⟩

theoremₛ segments_derives : Derives ZFL segments :=
  of_models (.zf .extensionality) fun _ => segments_models

theoremₛ segments_in_L_derives : Derives ZF (inL segments) :=
  in_L _ fun _ => segments_models

end InfinitaryCombinatorics.Jensen.Morass
