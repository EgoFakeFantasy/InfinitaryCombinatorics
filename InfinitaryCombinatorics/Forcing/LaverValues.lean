import InfinitaryCombinatorics.Forcing.LaverFusion
import InfinitaryCombinatorics.Forcing.ProperFamilies

/-! Properness by countable predense refinements and fusion.
The witnesses used at a stage are chosen before taking a countable trace. -/
namespace InfinitaryCombinatorics.Forcing.Laver
open Set Cardinal

private noncomputable def cover (D : Set Poset) : Algebra := ⨆ r : D, cone r.val

private theorem combine {I : Type} [Countable I] (D : Set Poset) (f : I → Algebra)
    (h : ∀ i, ∃ S : Set Poset, S.Countable ∧ S ⊆ D ∧ f i ≤ cover S) :
    ∃ S : Set Poset, S.Countable ∧ S ⊆ D ∧ (⨆ i, f i) ≤ cover S := by
  choose S c sub le using h
  exact ⟨⋃ i, S i,countable_iUnion c,iUnion_subset sub,iSup_le fun i =>
    (le i).trans (iSup_le fun j => le_iSup_of_le (⟨j.val,mem_iUnion.mpr ⟨i,j.property⟩⟩ :
      ↥(⋃ i, S i)) le_rfl)⟩

private theorem prepare (D : Set Poset) (x : Frame) :
    ∃ q, Keeps x q ∧ ∃ S : Set Poset, S.Countable ∧
      (DenseInOrder D → S ⊆ D ∧ cone q ≤ cover S) := by
  classical
  by_cases dense : DenseInOrder D
  case neg => exact ⟨x.p,⟨⟨le_rfl,rfl⟩,x.sub⟩,∅,countable_empty,fun e => (dense e).elim⟩
  let A : Set Algebra := {b | ∃ S : Set Poset, S.Countable ∧ S ⊆ D ∧ b ≤ cover S}
  have dec (p : Poset) : ∃ q, Pure q p ∧ ∃ a ∈ A, cone q ≤ a := by
    apply pure_refine
    · intro t _
      obtain ⟨r,l,h⟩ := dense t
      exact ⟨r,l,cone r,⟨{r},countable_singleton _,singleton_subset_iff.mpr h,
        le_iSup_of_le (⟨r,mem_singleton _⟩ : ↥({r} : Set Poset)) le_rfl⟩,le_rfl⟩
    intro I inf f
    exact ⟨_,combine D (fun i => (f i).val) (fun i => (f i).property),
      I,inf,fun j hj => ⟨⟨j,hj⟩,rfl,le_iSup (fun i => (f i).val) ⟨j,hj⟩⟩⟩
  choose q pureQ a ha cmp using fun i : x.F => dec (cut x.p i.val (x.sub _ i.property))
  obtain ⟨r,k,l⟩ := graft x q (fun i => (pureQ i).1.trans (cut_le _)) (fun i => (pureQ i).2)
  obtain ⟨S,c,sub,u⟩ := combine D a ha
  exact ⟨r,k,S,c,fun _ => ⟨sub,l.trans ((iSup_mono cmp).trans u)⟩⟩

theorem properOnClub : ProperOnClub Poset := by
  classical
  choose play keep S cnt hit using prepare
  let frames (p : Poset) := {x : Frame // x.p = p}
  have count (p : Poset) : Countable (frames p) := by
    apply Function.Injective.countable (f := fun x : frames p => x.val.F)
    rintro ⟨⟨a,F,_,_,_⟩,ha⟩ ⟨⟨b,G,_,_,_⟩,hb⟩ e
    simp only at ha hb e
    subst a b G
    rfl
  let W (D : Set Poset) (p : Poset) := ⋃ x : frames p, insert (play D x.val) (S D x.val)
  have small (D p) : (W D p).Countable := by
    let _ := count p
    exact countable_iUnion fun x => (cnt D x.val).insert _
  refine ⟨_,closedTrace_club small,fun M E h p hp => ?_⟩
  rcases E.eq_empty_or_nonempty with empty | ne
  · subst E
    exact ⟨p,le_rfl,fun _ hd => (notMem_empty _ hd).elim⟩
  have _ := h.2.1.to_subtype
  have _ := ne.to_subtype
  obtain ⟨e,onto⟩ := exists_surjective_nat E
  let d (n) := (e n).val
  obtain ⟨q,l,X,start,steps⟩ := fusion p (fun n => play (d n)) (fun n => keep _)
  have inside (n) (m : (X n).p ∈ M) : insert (play (d n) (X n)) (S (d n) (X n)) ⊆ M :=
    (subset_iUnion (fun x : frames (X n).p => insert (play (d n) x.val) (S (d n) x.val))
      ⟨X n,rfl⟩).trans (h.2.2 _ (e n).property _ m)
  have allM (n) : (X n).p ∈ M := by
    induction n with
    | zero => rwa [start]
    | succ n ih => rw [(steps n).1]; exact inside n ih (mem_insert _ _)
  refine ⟨q,l,fun D hd dense r rq => ?_⟩
  obtain ⟨n,en⟩ := onto ⟨D,hd⟩
  have eq : d n = D := congrArg Subtype.val en
  subst D
  obtain ⟨sub,le⟩ := hit (d n) (X n) dense
  obtain ⟨t,ht⟩ := compatible_piece (v := fun t : S (d n) (X n) => cone t.val)
    (cone_pos r) ((cone_mono (rq.trans (steps n).2.2)).trans le)
  exact ⟨t.val,⟨sub t.property,inside n (allM n) (mem_insert_of_mem _ t.property)⟩,cone_compat.mp ht⟩

theorem invariants_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    BaireSlalomValues Algebra ℵ₁ ∧ SplittingValues Algebra ℵ₁ ∧
    FamilyValues Algebra ℵ₁ :=
  ⟨properOnClub.baire_slalom_ch size ch,properOnClub.splitting_ch size ch,
    properOnClub.families_ch size ch⟩

end InfinitaryCombinatorics.Forcing.Laver
