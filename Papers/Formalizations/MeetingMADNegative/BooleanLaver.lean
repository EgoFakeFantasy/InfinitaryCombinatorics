import Formalizations.MeetingMADNegative.BooleanPacket
import Formalizations.MeetingMADNegative.ReadFusion
import Formalizations.MeetingMADNegative.SelectiveSlalom

/-!
# Actual bounded-name localization in the rich packet Boolean completion

First all node subtrees decide a finite prefix whose length is the
node's injective address plus one. Then each literal successor set
is homogeneously thinned at the SAME minimum budget, using the
selective fixed-arity slalom. On any branch the first address crossing
the target coordinate has a parent of smaller address. The finite
union of its possible local slaloms is therefore a global slalom.
-/
namespace Formalizations.MeetingMADNegative
open InfinitaryCombinatorics.Forcing
open scoped ENNReal InfinitaryCombinatorics.Forcing
open Filter

/-- Injective node addresses on every actual infinite packet branch
eventually cross any natural threshold. No increasing address
enumeration is presupposed. -/
theorem address_crossing (e : Node → ℕ) (he : Function.Injective e)
    (t : Node) (b : ℕ → Packet) (j : ℕ) :
    ∃ n, j ≤ e (t++branchPrefix b n) := by
  by_contra! hn
  let f : Fin (j+1) → Fin j := fun n => ⟨e (t++branchPrefix b n.val),hn n.val⟩
  have hf : Function.Injective f := by
    intro i l hh
    have hh' := he (congrArg Fin.val hh)
    have heq := congrArg List.length hh'
    simp only [List.length_append,List.length_ofFn] at heq
    exact Fin.ext (by omega)
  have hbad := Fintype.card_le_of_injective f hf
  simp at hbad

theorem BudgetTree.at_compatible_node {U E k w}
    (T P : BudgetTree U E k w) (hP : P.Stronger T)
    {u z : Node} (hu : Reach T.succ T.stem u)
    (hz : Reach P.succ P.stem z) (hp : u <+: z) :
    (P.restrictStem z hz).Stronger (T.restrictStem u hu) := by
  refine ⟨hu.from_prefix (hP.reach hz) hp,?_⟩
  intro v hv
  exact hP.2 v (hz.trans_same hv)

/-- Every actual node subtree can simultaneously read its prescribed
finite prefix in one common stronger condition. -/
theorem BudgetTree.read_all_prefixes {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    {E : Set (Set ℕ)} {k : Node → ℕ} {w : Node → ℝ≥0∞}
    (T : BudgetTree U E k w)
    (b : ℕ → ℕ) (v : (j : ℕ) → Fin (b j+1) → PacketAlgebra U E k w)
    (hv : PartitionName v) (e : Node → ℕ)
    (wf : ∀ t, w t < ∞) :
    ∃ S ≤ T, S.stem=T.stem ∧
      ∀ t, ∀ ht : Reach S.succ S.stem t,
        ∃ a : (i : Fin (e t+1)) → Fin (b i.val+1),
          ∀ i, cone (S.restrictStem t ht) ≤ v i.val (a i) := by
  classical
  let Result (P : BudgetTree U E k w) : Prop :=
    ∃ a : (i : Fin (e P.stem+1)) → Fin (b i.val+1),
      ∀ i, cone P ≤ v i.val (a i)
  have hmono : ∀ P Q : BudgetTree U E k w, Q.Stronger P → Q.stem=P.stem →
      Result P → Result Q := by
    intro P Q hQP hstem hP
    obtain ⟨a,ha⟩ := hP
    unfold Result
    rw [hstem]
    exact ⟨a,fun i => (cone_mono hQP).trans (ha i)⟩
  have hbase : ∀ ε : ℝ≥0∞, 0 < ε → ∀ P : BudgetTree U E k w,
      ∃ G : GraftedFront P (fun _ => True) ε P.stem, Result G.tree := by
    intro ε hε P
    obtain ⟨a,G,ha⟩ := P.pure_decide_prefix hu hs b v hv (e P.stem+1) wf hε
    refine ⟨G.forget,?_⟩
    unfold Result
    change ∃ a : (i : Fin (e G.tree.stem+1)) → Fin (b i.val+1),
      ∀ i, cone G.tree ≤ v i.val (a i)
    rw [G.stem_eq]
    exact ⟨a,ha⟩
  obtain ⟨δ,hδ,hδsum⟩ := ENNReal.exists_pos_sum_of_countable
    (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) ℕ
  obtain ⟨S,hstem,hST,hreads⟩ := BudgetTree.all_node_reads Result hmono hbase wf
    (fun n => δ n) (fun n => ENNReal.coe_pos.mpr (hδ n)) (hδsum.trans ENNReal.one_lt_top) T
  exact ⟨S,hST,hstem,hreads⟩

/-- Actual bounded-name localizer of a fixed explicit growing width.
Finite block recoding will turn this into any prescribed unbounded
width. -/
theorem BudgetTree.localize_bounded {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    {E : Set (Set ℕ)} {k : Node → ℕ} {w : Node → ℝ≥0∞}
    (T : BudgetTree U E k w)
    (b : ℕ → ℕ) (v : (j : ℕ) → Fin (b j+1) → PacketAlgebra U E k w)
    (hv : PartitionName v) (wf : ∀ t, w t < ∞) :
    ∃ S ≤ T, S.stem=T.stem ∧ ∃ Z : ∀ j, Finset (Fin (b j+1)),
      (∀ j, (Z j).card ≤ max 1 (j*2^(j+1))) ∧
      ∀ j, cone S ≤ event (v j) (fun a => a ∈ Z j) := by
  classical
  obtain ⟨e,he⟩ := Countable.exists_injective_nat Node
  obtain ⟨S,hST,hstem,hreads⟩ := T.read_all_prefixes hu hs b v hv e wf
  let I := {t : Node // Reach S.succ S.stem t}
  let root : I := ⟨S.stem,Reach.root⟩
  choose a ha using (fun i : I => hreads i.val i.property)
  let color (i : I) (Q : Packet) (j : ℕ) : Fin (b j+1) :=
    if hQ : Q ∈ S.succ i.val then
      let i' : I := ⟨child i.val Q,Reach.next i.property hQ⟩
      if hj : j < e i'.val+1 then a i' ⟨j,hj⟩ else ⟨0,Nat.zero_lt_succ _⟩
    else ⟨0,Nat.zero_lt_succ _⟩
  have hlocal : ∀ i : I, ∃ R : Set Packet, R ⊆ S.succ i.val ∧
      MinRichAt U E (k i.val) (S.minBudget i.val) R ∧
      ∃ Z : ∀ j, Finset (Fin (b j+1)),
        (∀ j, (Z j).card ≤ 2^(j+1)) ∧ ∀ Q ∈ R, ∀ j, color i Q j ∈ Z j :=
    fun i => selective_rich_slalom U hu hs (S.localRich i.val i.property) b (color i)
  choose R hR hmin Z hWidth hZ using hlocal
  let succ' (t : Node) : Set Packet :=
    if ht : Reach S.succ S.stem t then R ⟨t,ht⟩ else ∅
  have hS' (i : I) : succ' i.val = R i := by
    unfold succ'
    rw [dite_eq_left i.property]
  have hsub : ∀ t, succ' t ⊆ S.succ t := by
    intro t Q hQ
    by_cases ht : Reach S.succ S.stem t
    · rw [show succ' t = R ⟨t,ht⟩ from hS' ⟨t,ht⟩] at hQ
      exact hR ⟨t,ht⟩ hQ
    · simp [succ',ht] at hQ
  have hsame : ∀ t, Reach succ' S.stem t →
      MinRichAt U E (k t) (S.minBudget t) (succ' t) := by
    intro t ht
    let i : I := ⟨t,ht.mono hsub⟩
    rw [show succ' t = R i from hS' i]
    exact hmin i
  let S' := S.sameBudgetPrune succ' hsub hsame
  have hS'S : S'.Stronger S := S.sameBudgetPrune_stronger succ' hsub hsame
  let small (j : ℕ) : Set I := {i | e i.val < j}
  have finSmall (j : ℕ) : (small j).Finite :=
    (Set.finite_lt_nat j).preimage (he.comp Subtype.val_injective).injOn
  let smallF (j : ℕ) := (finSmall j).toFinset
  have hcard (j : ℕ) : (smallF j).card ≤ j := by
    have hh := Finset.card_image_of_injective (smallF j) (he.comp Subtype.val_injective)
    calc
      (smallF j).card = ((smallF j).image (fun i => e i.val)).card := hh.symm
      _ ≤ (Finset.range j).card := by
        apply Finset.card_le_card
        rintro x hx
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_range.mpr ((finSmall j).mem_toFinset.mp hi)
      _ = j := Finset.card_range j
  let Z' (j : ℕ) : Finset (Fin (b j+1)) :=
    if hj : j < e root.val+1 then {a root ⟨j,hj⟩}
    else (smallF j).biUnion (fun i => Z i j)
  refine ⟨S',hS'S.trans hST,hstem,Z',?_,?_⟩
  · intro j
    by_cases hj : j<e root.val+1
    · simp only [Z',dite_eq_left hj,Finset.card_singleton]
      exact le_max_left _ _
    · simp only [Z',hj,dite_false]
      apply le_trans _ (le_max_right _ _)
      calc
        ((smallF j).biUnion (fun i => Z i j)).card
            ≤ ∑ i ∈ smallF j, (Z i j).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ smallF j, 2^(j+1) := Finset.sum_le_sum (fun i _ => hWidth i j)
        _ = (smallF j).card * 2^(j+1) := by simp
        _ ≤ j*2^(j+1) := Nat.mul_le_mul_right _ (hcard j)
  · intro j
    apply cone_le_of_dense
    intro P hP
    by_cases hj : j<e root.val+1
    · have hP0 : P.Stronger (S.restrictStem S.stem Reach.root) :=
        hP.trans hS'S
      have hv0 : cone P ≤ v j (a root ⟨j,hj⟩) := (cone_mono hP0).trans (ha root ⟨j,hj⟩)
      have hmem0 : a root ⟨j,hj⟩ ∈ Z' j := by
        simp only [Z',dite_eq_left hj,Finset.mem_singleton]
      exact ⟨P,le_rfl,hv0.trans (le_iSup_of_le _ (le_iSup_of_le hmem0 le_rfl))⟩
    · obtain ⟨branch,hbranch⟩ := P.exists_branch hu
      obtain ⟨p,hp,hpath⟩ := hP.1.path
      have hbS' : IsPacketBranch S'.succ P.stem branch :=
        fun n => (hbranch n).restrict Reach.root hP.2
      have hbS'' : IsPacketBranch S'.succ (S'.stem++p) branch := hp ▸ hbS'
      let B := appendBranch p branch
      have hB : IsPacketBranch S'.succ S'.stem B := appendBranch_valid hpath hbS''
      let hcross := address_crossing e he S'.stem B j
      let m := Nat.find hcross
      have hm : j ≤ e (S'.stem++branchPrefix B m) := Nat.find_spec hcross
      have hmpos : 0 < m := by
        by_contra! hzero
        have hz : m=0 := by omega
        rw [hz] at hm
        have hm' : j ≤ e root.val := by
          change j ≤ e (S.stem++branchPrefix B 0) at hm
          simpa [root,branchPrefix] using hm
        omega
      let n := m-1
      have hn : n+1=m := by dsimp [n]; omega
      have hnlt : n<m := by omega
      have hnsmall : e (S'.stem++branchPrefix B n)<j := lt_of_not_ge (Nat.find_min hcross hnlt)
      let t := S'.stem++branchPrefix B n
      let Q := B n
      let u := child t Q
      have huEq : S'.stem++branchPrefix B m = u := by
        rw [← hn,branchPrefix_succ]
        simp [u,t,Q,child,List.append_assoc]
      have hularge : j≤e u := huEq ▸ hm
      have ht : Reach S'.succ S'.stem t := Reach.extend_path Reach.root (hB n)
      have hQ : Q ∈ S'.succ t := by
        have hh := hB (n+1)
        rw [branchPrefix_succ] at hh
        exact ((validPath_append _ _).mp hh).2.1
      have hu' : Reach S'.succ S'.stem u := Reach.next ht hQ
      let i : I := ⟨t,hS'S.reach ht⟩
      let i' : I := ⟨u,hS'S.reach hu'⟩
      have hQR : Q ∈ R i := by
        change Q ∈ succ' t at hQ
        rwa [show succ' t=R i from hS' i] at hQ
      have hQold : Q ∈ S.succ t := hR i hQR
      have hmem := hZ i Q hQR j
      have hj' : j < e i'.val+1 := by change j < e u+1; omega
      have hreadEq : color i Q j = a i' ⟨j,hj'⟩ := by
        unfold color
        rw [dite_eq_left hQold]
        rw [dite_eq_left (show j<e u+1 by omega)]
      rw [hreadEq] at hmem
      have hiSmall : i ∈ smallF j := (finSmall j).mem_toFinset.mpr hnsmall
      have hglobal : a i' ⟨j,hj'⟩ ∈ Z' j := by
        simp only [Z',hj,dite_false]
        exact Finset.mem_biUnion.mpr ⟨i,hiSmall,hmem⟩
      let z := P.stem++branchPrefix branch m
      have hzP : Reach P.succ P.stem z := Reach.extend_path Reach.root (hbranch m)
      have hprefix : u <+: z := by
        have hlong : S'.stem++branchPrefix B (p.length+m) = z := by
          rw [appendBranch_prefix,← List.append_assoc,← hp]
        rw [← huEq,← hlong]
        obtain ⟨r,hr⟩ := branchPrefix_prefix B (show m≤p.length+m by omega)
        exact ⟨r,by simpa [List.append_assoc] using congrArg (fun l => S'.stem++l) hr⟩
      let P' := P.restrictStem z hzP
      have hP'S : P'.Stronger (S.restrictStem u i'.property) :=
        S.at_compatible_node P (hP.trans hS'S) i'.property hzP hprefix
      have hval : cone P' ≤ v j (a i' ⟨j,hj'⟩) :=
        (cone_mono hP'S).trans (ha i' ⟨j,hj'⟩)
      exact ⟨P',P.restrictStem_stronger z hzP,
        hval.trans (le_iSup_of_le _ (le_iSup_of_le hglobal le_rfl))⟩

#print axioms BudgetTree.read_all_prefixes
#print axioms BudgetTree.localize_bounded

end Formalizations.MeetingMADNegative

