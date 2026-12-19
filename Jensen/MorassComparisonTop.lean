import MorassSegmentBranch

/-! # From a realization of the comparison table to the terminal row

Only the lower table needs a simultaneous realization. Every terminal
label then gives a different path, so one can apply the existing top
construction with no separately postulated large family of paths.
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

theoremₛ ThreadLine.small (line : ThreadLine Z G D h S u Q)
    (uk : M.mem u κ) : Few_d (pairs Z) κ Q := by
  obtain ⟨f,t⟩ := line.bijection.symm Z (pairs Z)
  exact ⟨u,uk,f,t.1⟩

theoremₛ ThreadLine.complete (line : ThreadLine Z G D κ S θ Q)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (width : NarrowLevels_d D κ κ) (st : Straighten_d D κ) :
    ∃ E A, Append_d D κ E θ A ∧ Simplified_d (pairs Z) κ θ E := by
  obtain ⟨f,t⟩ := line.bijection
  apply line.chain.complete base ht line.diag width st
  intro small
  have b := smaller Z (show M.CardinalLessOrEqual (pairs Z) θ Q from ⟨f,t.1⟩) small
  exact KP.mem_irrefl_d (ZF.modelsKP Z) θ ((ht.2 θ ht.1).mpr b)

set_predicate Placed_d / placedMorass_m (G B D h S) in M :=
  ⟪Addresses_d(D,h,S) ∧ RealizesBelow_d(G,D,h,S) ∧
    ∀ i ∈ h, ∀ x, rd_entry0_sat_l(i,x,B) → ∃ k a, Located_d(S,i,x,k,a)⟫

theoremₛ SegmentTable_d.top (tab : SegmentTable_d (pairs Z) ω κ θ B G)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (sys : SegmentSystem_d (pairs Z) ω κ θ B R) : NodeLine_d G κ θ :=
  tab.node_line base.hw base.lim ht.1 ⟨κ,(base.next ht).1⟩
    fun _ yt => ⟨.inl ⟨rfl,yt⟩,sys.2.2.1.1 _ yt⟩

theoremₛ SegmentTable_d.complete (tab : SegmentTable_d (pairs Z) ω κ θ B G)
    (base : Base Z ω κ) (ht : M.IsHartogsNumber (pairs Z) θ κ)
    (sys : SegmentSystem_d (pairs Z) ω κ θ B R)
    (d : Diagram_d D κ) (width : NarrowLevels_d D κ κ)
    (st : Straighten_d D κ) (placed : Placed_d G B D κ S) :
    ∃ Q E A, Threads_d G D κ S θ Q ∧ M.Equinumerous (pairs Z) θ Q ∧
      Chain_d D κ Q ∧ Append_d D κ E θ A ∧ Simplified_d (pairs Z) κ θ E := by
  have rows : NodeRows Z κ θ B := ⟨base.ord,ht.1,(base.next ht).1,sys.1⟩
  have prep := tab.prepared rows base.hw base.ord placed.1 placed.2.1 placed.2.2
  obtain ⟨Q,threads⟩ := threads_ex Z G D κ S θ
  have line : ThreadLine Z G D κ S θ Q :=
    ⟨⟨base.ord,d⟩,prep,tab.top base ht sys,threads⟩
  obtain ⟨E,A,a⟩ := line.complete base ht width st
  exact ⟨Q,E,A,threads,line.bijection,line.chain,a⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ComparisonTop_d / comparisonTop_m () in M using I :=
  ⟪∀ ω κ θ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → hartogs_sat_l(θ,κ) →
    ∃ B R G, SegmentSystem_d(ω,κ,θ,B,R) ∧ SegmentTable_d(ω,κ,θ,B,G) ∧
      Branching_d(G,κ) ∧ NodeLine_d(G,κ,θ) ∧
      ∀ D S, Diagram_d(D,κ) → NarrowLevels_d(D,κ,κ) → Straighten_d(D,κ) →
        Placed_d(G,B,D,κ,S) →
        ∃ Q E A, Threads_d(G,D,κ,S,θ,Q) ∧ Formula.satisfies_equinumerous_iff(θ,Q) ∧
          Chain_d(D,κ,Q) ∧ Append_d(D,κ,E,θ,A) ∧ Simplified_d(κ,θ,E)⟫

def comparisonTop : Sentence := ⟨comparisonTop_m,comparisonTop_m_freeClosed⟩

theoremₛ comparisonTop_models (H : M.Models ZFL) : M.SatisfiesSentence comparisonTop := by
  let Z := lZF H
  rw [Structure.satisfiesSentence_iff]
  intro f
  let ρ : Env M 0 := ⟨Fin.elim0,f⟩
  have old := (segments_sat_l (pairs Z) Z.1 ρ).mp
    ((Structure.satisfiesSentence_iff _ _).mp (segments_models H) f)
  apply (comparisonTop_sat_l (pairs Z) Z.1 ρ).mpr
  intro ω κ θ hw wk reg ht
  obtain ⟨_,B,R,_,_,_,sys⟩ := old ω κ θ hw wk reg ht
  have base : Base Z ω κ := ⟨js_zfc_l Z (H.2 _ .constructible),hw,wk,reg⟩
  have rows : NodeRows Z κ θ B := ⟨base.ord,ht.1,(base.next ht).1,sys.1⟩
  obtain ⟨G,tab⟩ := rows.table ω
  exact ⟨B,R,G,sys,tab,tab.branching rows hw base.ord,tab.top base ht sys,
    fun _ _ => tab.complete base ht sys⟩

theoremₛ comparisonTop_derives : Derives ZFL comparisonTop :=
  of_models (.zf .extensionality) fun _ => comparisonTop_models

theoremₛ comparisonTop_in_L_derives : Derives ZF (inL comparisonTop) :=
  in_L _ fun _ => comparisonTop_models

end InfinitaryCombinatorics.Jensen.Morass
