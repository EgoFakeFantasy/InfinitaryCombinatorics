import InfinitaryCombinatorics.Forcing.TraceClub
import InfinitaryCombinatorics.Forcing.Projection

/-! Recover master conditions from the preservation test on one
ground set. A single name reads a condition in each dense subset.
The failure sets for individual p are combined by a diagonal club. -/
namespace InfinitaryCombinatorics.Forcing
open Set

variable {P : Type}

def tracePair (M : Set P) (E : Set (Set P)) : Set (P ⊕ Set P) :=
  Sum.inl '' M ∪ Sum.inr '' E

@[simp] private theorem left_mem {M : Set P} {E : Set (Set P)} {p : P} :
    Sum.inl p ∈ tracePair M E ↔ p ∈ M := by simp [tracePair]

@[simp] private theorem right_mem {M : Set P} {E : Set (Set P)} {D : Set P} :
    Sum.inr D ∈ tracePair M E ↔ D ∈ E := by simp [tracePair]

private theorem unpack (A : Set (P ⊕ Set P)) :
    tracePair (Sum.inl ⁻¹' A) (Sum.inr ⁻¹' A) = A := by
  ext x
  cases x <;> simp

theorem CountableClub.traces {C : Set (Set (P ⊕ Set P))} (club : CountableClub C) :
    ClubTraces (fun M E => tracePair M E ∈ C) := by
  refine ⟨?_,?_,?_⟩
  · intro M E h
    have c := club.1 (tracePair M E) h
    exact ⟨(c.preimage Sum.inl_injective).mono (fun _ hp => left_mem.mpr hp),
      (c.preimage Sum.inr_injective).mono (fun _ hd => right_mem.mpr hd)⟩
  · intro M cm E ce
    have c : (tracePair M E).Countable := (cm.image _).union (ce.image _)
    obtain ⟨A,h,l⟩ := club.2.1 _ c
    refine ⟨Sum.inl ⁻¹' A,Sum.inr ⁻¹' A,fun _ hp => l (left_mem.mpr hp),
      fun _ hd => l (right_mem.mpr hd),?_⟩
    change tracePair (Sum.inl ⁻¹' A) (Sum.inr ⁻¹' A) ∈ C
    rwa [unpack]
  intro M E m e h
  have increasing : Monotone (fun n => tracePair (M n) (E n)) :=
    fun _ _ le => union_subset_union (image_mono (m le)) (image_mono (e le))
  have eq : tracePair (⋃ n, M n) (⋃ n, E n) = ⋃ n, tracePair (M n) (E n) := by
    ext x
    cases x <;> simp
  rw [eq]
  exact club.2.2 _ increasing h

variable [Preorder P]

/-- Each dense set receives a Boolean choice of a condition in it.
The chosen value is below the corresponding cone. -/
private theorem dense_choice (p : P) :
    ∃ v : (Finset (P ⊕ Set P) × ℕ) → (P ⊕ Set P) → Completion P, PartitionName v ∧
      ∀ D : Set P, DenseInOrder D → ∀ x, v ({Sum.inr D},0) x ≠ ⊥ →
        ∃ t ∈ D, x = Sum.inl t ∧ v ({Sum.inr D},0) x ≤ cone t := by
  classical
  let target (s : Finset (P ⊕ Set P)) (D : Set P) := s = {Sum.inr D} ∧ DenseInOrder D
  let b (s : Finset (P ⊕ Set P)) (x : P ⊕ Set P) :=
    ⨅ D, ⨅ _ : target s D, ⨆ t ∈ D, ⨆ _ : x = Sum.inl t, cone t
  have total (s) : (⨆ x, b s x) = ⊤ := by
    apply top_unique
    apply Heyting.Regular.coe_le_coe.mp
    intro r _
    apply cone_le.mp
    apply cone_le_iSup_iff.mpr
    intro u _
    by_cases ex : ∃ D, target s D
    · obtain ⟨D,e,d⟩ := ex
      obtain ⟨t,tu,ht⟩ := d u
      refine ⟨t,tu,Sum.inl t,le_iInf fun F => le_iInf fun h => ?_⟩
      have eq : D = F := by simpa using e.symm.trans h.1
      subst F
      exact le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le rfl le_rfl))
    exact ⟨u,le_rfl,Sum.inl p,le_iInf fun D => le_iInf fun h => (ex ⟨D,h⟩).elim⟩
  choose w le all dis using fun s => refine_cover (b s) (total s)
  refine ⟨fun i => w i.1,⟨fun _ => all _,fun _ => dis _⟩,?_⟩
  intro D d x nz
  let s : Finset (P ⊕ Set P) := {Sum.inr D}
  have bound : w s x ≤ ⨆ t ∈ D, ⨆ _ : x = Sum.inl t, cone t :=
    (le s x).trans ((iInf_le _ D).trans (iInf_le _ (show target s D from ⟨rfl,d⟩)))
  have pos : (⨆ t ∈ D, ⨆ _ : x = Sum.inl t, cone t) ≠ ⊥ :=
    fun h => nz (bot_unique (bound.trans_eq h))
  obtain ⟨t,ht⟩ := positive_join pos
  obtain ⟨mem,h⟩ := positive_join ht
  obtain ⟨eq,_⟩ := positive_join h
  refine ⟨t,mem,eq,bound.trans (iSup_le fun u => iSup_le fun _ => iSup_le fun he => ?_)⟩
  exact (congrArg cone (Sum.inl.inj (he.symm.trans eq))).le

private theorem master_rule (pres : PreservesStationary P (P ⊕ Set P)) (p : P) :
    ∃ F : Finset (P ⊕ Set P) → Set (P ⊕ Set P), (∀ s, (F s).Countable) ∧
      ∀ A : Set (P ⊕ Set P), A.Countable → ClosedUnder F A →
        ∃ q ≤ p, Master q (Sum.inl ⁻¹' A) (Sum.inr ⁻¹' A) := by
  classical
  let S := {A : Set (P ⊕ Set P) | A.Countable ∧
    ¬ ∃ q ≤ p, Master q (Sum.inl ⁻¹' A) (Sum.inr ⁻¹' A)}
  have nonstat : ¬ CountableStationary S := by
    intro stat
    obtain ⟨v,hv,spec⟩ := dense_choice p
    obtain ⟨q,qp,A,ha,cl⟩ := pres S stat v hv p
    refine ha.2 ⟨q,qp,?_⟩
    intro D hd d r rq
    have sub : (({Sum.inr D} : Finset (P ⊕ Set P)) : Set (P ⊕ Set P)) ⊆ A := by
      rw [Finset.coe_singleton,singleton_subset_iff]
      exact hd
    have l := (cone_mono rq).trans (cl _ sub 0)
    obtain ⟨x,nz⟩ := hv.possible (cone_pos r) ({Sum.inr D},0)
    have hx := event_of_compatible (T := (· ∈ A)) hv nz l
    obtain ⟨t,ht,eq,b⟩ := spec D d x (fun e => nz (by rw [e,inf_bot_eq]))
    subst x
    refine ⟨t,⟨ht,hx⟩,cone_compat.mp ?_⟩
    exact fun e => nz (bot_unique ((inf_le_inf_left _ b).trans_eq e))
  by_contra bad
  apply nonstat
  refine ⟨fun _ h => h.1,fun F small => ?_⟩
  by_contra no
  apply bad
  refine ⟨F,small,fun A ca cl => ?_⟩
  by_contra miss
  exact no ⟨A,⟨ca,miss⟩,cl⟩

theorem properOnClub_of_stationary (pres : PreservesStationary P (P ⊕ Set P)) :
    ProperOnClub P := by
  choose F small meet using master_rule pres
  let G : P ⊕ Set P → Finset (P ⊕ Set P) → Set (P ⊕ Set P) :=
    Sum.elim F (fun _ _ => ∅)
  have g (x s) : (G x s).Countable := by
    cases x with
    | inl p => exact small p s
    | inr _ => exact countable_empty
  obtain ⟨C,club,diag⟩ := diagonal_club g
  refine ⟨_,club.traces,fun M E h p hp => ?_⟩
  obtain ⟨q,l,master⟩ := meet p _ (club.1 _ h) (diag _ h _ (left_mem.mpr hp))
  refine ⟨q,l,?_⟩
  intro D hd d r rq
  obtain ⟨t,ht,c⟩ := master D (right_mem.mpr hd) d r rq
  exact ⟨t,⟨ht.1,left_mem.mp ht.2⟩,c⟩

theorem properOnClub_iff_stationary :
    ProperOnClub P ↔ ∀ X : Type, PreservesStationary P X :=
  ⟨fun h _ => h.preserves_stationary,fun h => properOnClub_of_stationary (h _)⟩

/-- This supplies the exact Boolean join, with a possibly
different ground witness below different strengthenings. -/
theorem preservesStationary_iff_value {X : Type} :
    PreservesStationary P X ↔
      ∀ S : Set (Set X), CountableStationary S →
      ∀ v : (Finset X × ℕ) → X → Completion P, PartitionName v →
        (⨆ A : S, ⨅ s : Finset X, ⨅ _ : (s : Set X) ⊆ A.val,
          ⨅ n, event (v (s,n)) (· ∈ A.val)) = ⊤ := by
  constructor
  · intro pres S stat v hv
    apply top_unique
    apply Heyting.Regular.coe_le_coe.mp
    intro p _
    apply cone_le.mp
    refine cone_le_iSup_iff.mpr fun r _ => ?_
    obtain ⟨q,l,A,h,cl⟩ := pres S stat v hv r
    exact ⟨q,l,⟨A,h⟩,le_iInf fun s => le_iInf fun hs => le_iInf (cl s hs)⟩
  intro h S stat v hv p
  obtain ⟨q,l,A,cl⟩ := cone_le_iSup_iff.mp
    (le_top.trans (h S stat v hv).ge : cone p ≤ _) p le_rfl
  exact ⟨q,l,A.val,A.property,fun s hs n => cl.trans
    ((iInf_le _ s).trans ((iInf_le _ hs).trans (iInf_le _ n)))⟩


end InfinitaryCombinatorics.Forcing
