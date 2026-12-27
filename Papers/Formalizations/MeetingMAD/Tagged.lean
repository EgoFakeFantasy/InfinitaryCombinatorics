import Formalizations.MeetingMAD.Square

namespace Formalizations.MeetingMAD

open Set
universe u
variable {α : Type u}

/-- A set on the disjoint union of the actual finite physical blocks. -/
def Tagged (D : Bank α) := {p : ℕ × α // p.2 ∈ D p.1}

def trace (D : Bank α) (S : Set (Tagged D)) : Bank α :=
  fun n => {a | ∃ ha : a ∈ D n, (⟨(n,a),ha⟩ : Tagged D) ∈ S}

def assemble (D : Bank α) (R : Bank α) : Set (Tagged D) :=
  {p | p.val.2 ∈ R p.val.1}

theorem trace_admissible (D : Bank α) (S : Set (Tagged D)) : Admissible D (trace D S) :=
  fun n a ha => ha.choose

theorem trace_mono {D : Bank α} {S T : Set (Tagged D)} (h : S ⊆ T) :
    ∀ n, trace D S n ⊆ trace D T n :=
  fun n _ ⟨ha,hs⟩ => ⟨ha,h hs⟩

theorem assemble_trace (D : Bank α) (S : Set (Tagged D)) :
    assemble D (trace D S) = S := by
  ext p
  constructor
  · rintro ⟨ha,hs⟩
    exact hs
  · intro hs
    exact ⟨p.property,hs⟩

theorem trace_assemble {D : Bank α} {R : Bank α} (h : Admissible D R) :
    trace D (assemble D R) = R := by
  funext n
  ext a
  constructor
  · rintro ⟨_,ha⟩
    exact ha
  · intro ha
    exact ⟨h n ha,ha⟩

theorem trace_union (D : Bank α) (S T : Set (Tagged D)) :
    trace D (S ∪ T) = fun n => trace D S n ∪ trace D T n := by
  funext n
  ext a
  constructor
  · rintro ⟨ha,hS | hT⟩
    · exact Or.inl ⟨ha,hS⟩
    · exact Or.inr ⟨ha,hT⟩
  · rintro (⟨ha,hS⟩ | ⟨ha,hT⟩)
    · exact ⟨ha,Or.inl hS⟩
    · exact ⟨ha,Or.inr hT⟩

theorem trace_empty (D : Bank α) : trace D (∅ : Set (Tagged D)) = fun _ => ∅ := by
  funext n
  ext a
  constructor
  · rintro ⟨ha,h⟩; exact h
  · intro h; exact h.elim

theorem trace_univ (D : Bank α) : trace D (Set.univ : Set (Tagged D)) = D := by
  funext n
  ext a
  exact ⟨fun ⟨ha,_⟩ => ha, fun ha => ⟨ha,Set.mem_univ _⟩⟩

/-- A bounded initial segment of the tagged carrier is finite when the
physical blocks are finite. -/
theorem finite_tag_prefix {D : Bank α} (hD : ∀ n, (D n).Finite) (N : ℕ) :
    {p : Tagged D | p.val.1 < N}.Finite := by
  classical
  let E : Set (ℕ × α) := ⋃ n ∈ (↑(Finset.range N) : Set ℕ), {n} ×ˢ D n
  have hE : E.Finite :=
    (Finset.range N).finite_toSet.biUnion (fun n _ => (Set.finite_singleton n).prod (hD n))
  apply (hE.preimage Subtype.val_injective.injOn).subset
  intro p hp
  exact Set.mem_iUnion₂.mpr ⟨p.val.1,Finset.mem_range.mpr hp,rfl,p.property⟩

/-- Finite tagged subsets have no points in sufficiently late rows. -/
theorem finite_trace_empty {D : Bank α} {S : Set (Tagged D)} (hS : S.Finite) :
    ∃ N, ∀ n ≥ N, trace D S n = ∅ := by
  have hfin := hS.image (fun p => p.val.1)
  obtain ⟨M,hM⟩ := hfin.bddAbove
  refine ⟨M+1,fun n hn => Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro a ha
  obtain ⟨hd,hs⟩ := ha
  have hle := hM (Set.mem_image_of_mem (fun p : Tagged D => p.val.1) hs)
  change n ≤ M at hle
  omega

/-- Exact correspondence between finite-error inclusion on physical tagged
sets and eventual inclusion of their finite block traces. -/
theorem tailSubset_trace_iff {D : Bank α} (hD : ∀ n, (D n).Finite)
    (S T : Set (Tagged D)) : TailSubset (trace D S) (trace D T) ↔ (S \ T).Finite := by
  constructor
  · rintro ⟨N,hN⟩
    apply (finite_tag_prefix hD N).subset
    intro p hp
    by_contra hn
    change ¬p.val.1 < N at hn
    exact hp.2 ((hN p.val.1 (by omega) ⟨p.property,hp.1⟩).choose_spec)
  · intro h
    obtain ⟨N,hN⟩ := finite_trace_empty h
    refine ⟨N,fun n hn a ha => ?_⟩
    obtain ⟨hd,hs⟩ := ha
    refine ⟨hd,?_⟩
    by_contra ht
    have hmem : a ∈ trace D (S \ T) n := ⟨hd,hs,ht⟩
    rw [hN n hn] at hmem
    exact hmem

/-- Exact correspondence between finite physical intersections and
eventual row disjointness. -/
theorem tailDisjoint_trace_iff {D : Bank α} (hD : ∀ n, (D n).Finite)
    (S T : Set (Tagged D)) :
    TailDisjoint (trace D S) (trace D T) ↔ (S ∩ T).Finite := by
  constructor
  · rintro ⟨N,hN⟩
    apply (finite_tag_prefix hD N).subset
    intro p hp
    by_contra hn
    change ¬p.val.1 < N at hn
    exact Set.disjoint_left.mp (hN p.val.1 (by omega))
      ⟨p.property,hp.1⟩ ⟨p.property,hp.2⟩
  · intro h
    obtain ⟨N,hN⟩ := finite_trace_empty h
    refine ⟨N,fun n hn => Set.disjoint_left.mpr ?_⟩
    intro a ha hb
    obtain ⟨hd,hs⟩ := ha
    obtain ⟨hd',ht⟩ := hb
    have hmem : a ∈ trace D (S ∩ T) n := ⟨hd,hs,ht⟩
    rw [hN n hn] at hmem
    exact hmem

def ActualDirected {D : Bank α} (F : Set (Set (Tagged D))) : Prop :=
  ∀ f : ℕ → Set (Tagged D), (∀ i, f i ∈ F) →
    ∃ U ∈ F, ∀ i, (f i \ U).Finite

theorem ActualDirected.traces {D : Bank α} (hD : ∀ n, (D n).Finite)
    {F : Set (Set (Tagged D))} (hF : ActualDirected F) :
    CountablyDirected (trace D '' F) := by
  classical
  intro f hf
  choose g hg he using hf
  obtain ⟨U,hU,hup⟩ := hF g hg
  refine ⟨trace D U,⟨U,hU,rfl⟩,fun i => ?_⟩
  rw [← he i]
  exact (tailSubset_trace_iff hD (g i) U).2 (hup i)

/-- The finite-clique ideal receiver for actual sets in the tagged carrier,
with the true mod-finite order and finite intersections. -/
theorem actual_clique_robust_escape (r : ℕ) (hr : 0 < r) (V : VertexBank)
    (R : Set (Tagged (fun n => edgeDomain r (V n))))
    (hR : Positive (fun n => cliqueRank r (V n)) (trace _ R))
    (F : Set (Set (Tagged (fun n => edgeDomain r (V n)))))
    (hF : ActualDirected F)
    (hs : ∀ A ∈ F, Small (fun n => cliqueRank r (V n)) (trace _ A)) :
    ∃ S ⊆ R, Positive (fun n => cliqueRank r (V n)) (trace _ S) ∧
      ∀ A ∈ F, (S ∩ A).Finite := by
  let D : Bank (Finset ℕ) := fun n => edgeDomain r (V n)
  have hD : ∀ n, (D n).Finite := by
    intro n
    apply ((V n).powerset).finite_toSet.subset
    exact fun e he => Finset.mem_powerset.mpr he.1
  have hsmall : ∀ A ∈ trace D '' F, Small (fun n => cliqueRank r (V n)) A := by
    rintro _ ⟨A,hA,rfl⟩
    exact hs A hA
  obtain ⟨T,hTR,hT,hpos,hdis⟩ := clique_robust_directed_escape r hr V (trace D R) hR
    (trace D '' F) (hF.traces hD) hsmall
  let S := assemble D T
  have hEq : trace D S = T := trace_assemble hT
  refine ⟨S,?_,by rw [hEq]; exact hpos,?_⟩
  · intro p hp
    have hin := hTR p.val.1 hp
    exact hin.choose_spec
  · intro A hA
    apply (tailDisjoint_trace_iff hD S A).1
    rw [hEq]
    exact hdis (trace D A) ⟨A,hA,rfl⟩

end Formalizations.MeetingMAD