import InfinitaryCombinatorics.Forcing.Mathias
import InfinitaryCombinatorics.Forcing.SmallSplitting

/-! Mathias master conditions by finite stem bookkeeping. At stage k,
thin the reservoir for the first k+1 dense sets and every stem in [0,k].
The maximum of an actual deciding stem determines which stage to use. -/
namespace InfinitaryCombinatorics.Forcing.Mathias
open Set Cardinal

private def Candidate (D : Set Poset) (p : Poset) (s : Finset ℕ) (t : Poset) :=
  t ∈ D ∧ t.stem = s ∧ t.pool ⊆ p.pool

private noncomputable def selectPool (D : Set Poset) (p : Poset) (s : Finset ℕ) : Poset := by
  classical
  exact if h : ∃ t, Candidate D p s t then h.choose else p

private theorem prepare {M : Set Poset} (d : ℕ → Set Poset)
    (cl : ∀ i, ∀ p ∈ M, ∀ s, selectPool (d i) p s ∈ M)
    (F : Finset (ℕ × Finset ℕ)) (p : M) :
    ∃ q : M, q.val.pool ⊆ p.val.pool ∧
      ∀ z ∈ F, ∀ u, Candidate (d z.1) q.val z.2 u → ∃ t ∈ d z.1 ∩ M, u ≤ t := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨p,Subset.rfl,by simp⟩
  | @insert z F _ ih =>
    obtain ⟨q,sub,ok⟩ := ih
    by_cases ex : ∃ t, Candidate (d z.1) q.val z.2 t
    · have mem := cl z.1 q.val q.property z.2
      rw [selectPool,dif_pos ex] at mem
      obtain ⟨hd,es,inc⟩ := ex.choose_spec
      refine ⟨⟨ex.choose,mem⟩,inc.trans sub,fun w hw u h => ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | old
      · have eq := es.trans h.2.1.symm
        exact ⟨_,⟨hd,mem⟩,eq.subset,h.2.2,fun i hi hn => (hn (eq.symm.subset hi)).elim⟩
      exact ok w old u ⟨h.1,h.2.1,h.2.2.trans inc⟩
    refine ⟨q,sub,fun w hw u h => ?_⟩
    rcases Finset.mem_insert.mp hw with rfl | old
    · exact (ex ⟨u,h⟩).elim
    exact ok w old u h

theorem properOnClub : ProperOnClub Poset := by
  classical
  refine ⟨_,closedTrace_club (W := fun D p => range (selectPool D p))
    (fun _ _ => countable_range _),fun M E h p hp => ?_⟩
  rcases E.eq_empty_or_nonempty with empty | ne
  · subst E
    exact ⟨p,le_rfl,fun _ hd => (notMem_empty _ hd).elim⟩
  haveI := h.2.1.to_subtype
  haveI := ne.to_subtype
  obtain ⟨e,onto⟩ := exists_surjective_nat E
  let d (i) := (e i).val
  have cl : ∀ i, ∀ r ∈ M, ∀ s, selectPool (d i) r s ∈ M :=
    fun i r hr s => h.2.2 _ (e i).property r hr ⟨s,rfl⟩
  let jobs (k) := (Finset.range (k+1)) ×ˢ (Finset.range (k+1)).powerset
  choose step hs using fun k => prepare d cl (jobs k)
  let B (n : ℕ) : M := Nat.rec ⟨p,hp⟩ step n
  have dec : Antitone (fun n => (B n).val.pool) :=
    antitone_nat_of_succ_le fun n => (hs n (B n)).1
  obtain ⟨q,l,_,tail⟩ := diagonal p (fun n => (B n).val) rfl dec
  refine ⟨q,l,fun D hd dense r hr => ?_⟩
  obtain ⟨i,hi⟩ := onto ⟨D,hd⟩
  have ed : d i = D := congrArg Subtype.val hi
  obtain ⟨m,hm,gt⟩ := above r i
  obtain ⟨u,hu,mem⟩ := dense (addPoint r m hm)
  have le := hu.trans (addPoint_le hm)
  have uq := le.trans hr
  have mm : m ∈ u.stem := hu.1 (Finset.mem_insert_self _ _)
  let k := u.stem.max' ⟨m,mm⟩
  have mk : m ≤ k := Finset.le_max' _ _ mm
  have km : k ∈ u.stem := Finset.max'_mem _ _
  have kq : k ∈ q.pool :=
    uq.2.2 k km fun old => mk.not_gt (r.later k (hr.1 old) m hm)
  have job : (i,u.stem) ∈ jobs k := Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (gt.le.trans mk)),
      Finset.mem_powerset.mpr fun j hj =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' _ _ hj))⟩
  have pool : u.pool ⊆ (B (k+1)).val.pool :=
    fun j hj => tail k kq j (uq.2.1 hj) (u.later k km j hj)
  obtain ⟨t,ht,ut⟩ := (hs k (B k)).2 (i,u.stem) job u ⟨show u ∈ d i from ed.symm ▸ mem,rfl,pool⟩
  exact ⟨t,⟨ed ▸ (show t ∈ d i from ht.1),ht.2⟩,u,le,ut⟩

theorem invariants_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    BaireSlalomValues (Completion Poset) ℵ₁ ∧ SplittingValues (Completion Poset) ℵ₁ :=
  ⟨properOnClub.baire_slalom_ch size ch,properOnClub.splitting_ch size ch⟩

end InfinitaryCombinatorics.Forcing.Mathias
