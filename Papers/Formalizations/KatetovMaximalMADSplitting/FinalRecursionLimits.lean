import Formalizations.KatetovMaximalMADSplitting.StageState
import Mathlib.SetTheory.Cardinal.Arithmetic

namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set Cardinal MADTheory SetIdeal
noncomputable section
set_option linter.unusedSectionVars false
variable {E : SIndex → Set ℕ}

/-- A nonempty increasing chain of actual recursive states. -/
structure StageChain (E : SIndex → Set ℕ) (ι : Type) [LinearOrder ι] where
  stage : ι → Stage E
  mono : ∀ i j, i ≤ j → (stage j).FreshExtends (stage i)

namespace StageChain
variable {ι : Type} [LinearOrder ι] [Nonempty ι] (C : StageChain E ι)

theorem monoP {i j : ι} (h : i ≤ j) : (C.stage i).P ≤ (C.stage j).P :=
  (C.mono i j h).1.choose

theorem monoSeeds {i j : ι} (h : i ≤ j) : (C.stage i).seeds ⊆ (C.stage j).seeds :=
  (C.mono i j h).1.choose_spec.1

theorem monoPrimitive {i j : ι} (h : i ≤ j) :
    (C.stage i).primitive ⊆ (C.stage j).primitive :=
  (C.mono i j h).1.choose_spec.2.1

theorem monoSmall {i j : ι} (h : i ≤ j) :
    (C.stage i).small ⊆ (C.stage j).small :=
  (C.mono i j h).1.choose_spec.2.2.1

def P : Submonoid MapClass where
  carrier := ⋃ i, ((C.stage i).P : Set MapClass)
  one_mem' := mem_iUnion.mpr ⟨Classical.choice inferInstance, Submonoid.one_mem _⟩
  mul_mem' := by
    intro p q hp hq
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    obtain ⟨j,hj⟩ := mem_iUnion.mp hq
    exact mem_iUnion.mpr ⟨max i j, Submonoid.mul_mem _
      (C.monoP (le_max_left i j) hi) (C.monoP (le_max_right i j) hj)⟩

def embed (i : ι) (p : (C.stage i).P) : C.P :=
  ⟨p.val,mem_iUnion.mpr ⟨i,p.property⟩⟩

theorem exists_contains (p : C.P) : ∃ i, p.val ∈ (C.stage i).P :=
  mem_iUnion.mp p.property

theorem pair_stage (p q : C.P) : ∃ i, p.val ∈ (C.stage i).P ∧ q.val ∈ (C.stage i).P := by
  obtain ⟨i,hi⟩ := C.exists_contains p
  obtain ⟨j,hj⟩ := C.exists_contains q
  exact ⟨max i j,C.monoP (le_max_left i j) hi,C.monoP (le_max_right i j) hj⟩

def gcdStage (p q : C.P) : ι := Classical.choose (C.pair_stage p q)

def gcd (p q : C.P) : C.P :=
  C.embed (C.gcdStage p q) ((C.stage (C.gcdStage p q)).M.gcd
    ⟨p.val,(Classical.choose_spec (C.pair_stage p q)).1⟩
    ⟨q.val,(Classical.choose_spec (C.pair_stage p q)).2⟩)

theorem gcd_agrees (i : ι) (p q : C.P)
    (hp : p.val ∈ (C.stage i).P) (hq : q.val ∈ (C.stage i).P) :
    (C.gcd p q).val = ((C.stage i).M.gcd ⟨p.val,hp⟩ ⟨q.val,hq⟩).val := by
  let j := C.gcdStage p q
  have hj := Classical.choose_spec (C.pair_stage p q)
  change ((C.stage j).M.gcd ⟨p.val,hj.1⟩ ⟨q.val,hj.2⟩).val = _
  rcases le_total j i with h|h
  · have hg := (C.mono j i h).1.choose_spec.2.2.2
    exact (hg ⟨p.val,hj.1⟩ ⟨q.val,hj.2⟩).symm
  · have hg := (C.mono i j h).1.choose_spec.2.2.2
    exact hg ⟨p.val,hp⟩ ⟨q.val,hq⟩

def M : MapSystem C.P :=
  mapSystemOfSubmonoid C.P
    (by
      intro p q hpq
      obtain ⟨i,hp,hq⟩ := C.pair_stage p q
      let p' : (C.stage i).P := ⟨p.val,hp⟩
      let q' : (C.stage i).P := ⟨q.val,hq⟩
      have h : (range ((C.stage i).M.repr p') ∩ range ((C.stage i).M.repr q')).Infinite := by
        rw [(C.stage i).compatible p',(C.stage i).compatible q']
        exact hpq
      rcases (C.stage i).M.compare p' q' h with ⟨r,hr⟩|⟨r,hr⟩
      · exact Or.inl ⟨C.embed i r,Subtype.ext (congrArg (fun x : (C.stage i).P => x.val) hr)⟩
      · exact Or.inr ⟨C.embed i r,Subtype.ext (congrArg (fun x : (C.stage i).P => x.val) hr)⟩)
    C.gcd
    (by
      intro p q
      obtain ⟨i,hp,hq⟩ := C.pair_stage p q
      let p' : (C.stage i).P := ⟨p.val,hp⟩
      let q' : (C.stage i).P := ⟨q.val,hq⟩
      obtain ⟨a,b,ha,hb⟩ := (C.stage i).M.gcd_divides p' q'
      refine ⟨C.embed i a,C.embed i b,Subtype.ext ?_,Subtype.ext ?_⟩
      · change p.val = a.val * (C.gcd p q).val
        rw [C.gcd_agrees i p q hp hq]
        exact congrArg Subtype.val ha
      · change q.val = b.val * (C.gcd p q).val
        rw [C.gcd_agrees i p q hp hq]
        exact congrArg Subtype.val hb)
    (by
      intro p q d hp hq
      obtain ⟨a,ha⟩ := hp
      obtain ⟨b,hb⟩ := hq
      obtain ⟨i,hpi,hqi⟩ := C.pair_stage p q
      obtain ⟨j,hdj,haj⟩ := C.pair_stage d a
      obtain ⟨k,hbk⟩ := C.exists_contains b
      let s := max i (max j k)
      have hi : i ≤ s := le_max_left _ _
      have hj : j ≤ s := (le_max_left _ _).trans (le_max_right _ _)
      have hk : k ≤ s := (le_max_right _ _).trans (le_max_right _ _)
      let p' : (C.stage s).P := ⟨p.val,C.monoP hi hpi⟩
      let q' : (C.stage s).P := ⟨q.val,C.monoP hi hqi⟩
      let d' : (C.stage s).P := ⟨d.val,C.monoP hj hdj⟩
      let a' : (C.stage s).P := ⟨a.val,C.monoP hj haj⟩
      let b' : (C.stage s).P := ⟨b.val,C.monoP hk hbk⟩
      obtain ⟨t,ht⟩ := (C.stage s).M.gcd_greatest p' q' d'
        ⟨a',Subtype.ext (congrArg (fun x : C.P => x.val) ha)⟩
        ⟨b',Subtype.ext (congrArg (fun x : C.P => x.val) hb)⟩
      refine ⟨C.embed s t,Subtype.ext ?_⟩
      change (C.gcd p q).val = t.val*d.val
      rw [C.gcd_agrees s p q p'.property q'.property]
      exact congrArg Subtype.val ht)

def seeds : Set (Set ℕ) := ⋃ i, (C.stage i).seeds
def primitive : Set (MapClass × Label) := ⋃ i, (C.stage i).primitive
def small : Set (Set ℕ × Label) := ⋃ i, (C.stage i).small

theorem family_subset (i : ι) :
    (C.stage i).family ⊆ ReducedFamily C.M C.seeds := by
  rintro _ ⟨hi,p,q,A,hA,hr,rfl⟩
  let p' := C.embed i p
  let q' := C.embed i q
  have hr' : Reduced C.M p' q' := by
    apply Subtype.ext
    change (C.gcd p' q').val = 1
    rw [C.gcd_agrees i p' q' p.property q.property]
    exact congrArg Subtype.val hr
  have he : ReducedImage C.M p' q' A = ReducedImage (C.stage i).M p q A := by
    simp only [ReducedImage,(C.stage i).compatible]
    rfl
  exact ⟨hi,p',q',A,mem_iUnion.mpr ⟨i,hA⟩,hr',he.symm⟩

theorem seed_independent : SeedIndependent C.M C.seeds := by
  intro A hA B hB p q hne
  obtain ⟨i,hi⟩ := mem_iUnion.mp hA
  obtain ⟨j,hj⟩ := mem_iUnion.mp hB
  obtain ⟨k,hpk,hqk⟩ := C.pair_stage p q
  let s := max i (max j k)
  have hi' : i ≤ s := le_max_left _ _
  have hj' : j ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have hk' : k ≤ s := (le_max_right _ _).trans (le_max_right _ _)
  let p' : (C.stage s).P := ⟨p.val,C.monoP hk' hpk⟩
  let q' : (C.stage s).P := ⟨q.val,C.monoP hk' hqk⟩
  have hne' : A ≠ B ∨ p' ≠ q' := hne.imp id
    (fun h he => h (Subtype.ext (congrArg (fun x : (C.stage s).P => x.val) he)))
  have h := (C.stage s).seedInd A (C.monoSeeds hi' hi) B (C.monoSeeds hj' hj) p' q' hne'
  rw [(C.stage s).compatible p',(C.stage s).compatible q'] at h
  exact h

/-- Fresh labels imply each fibre of the union is already contained in a single
old fibre, even at limits of small cofinality. -/
theorem primitive_count (l : Label) :
    #{p : MapClass | (p,l) ∈ C.primitive} < R0.splittingNumber := by
  by_cases h : ∃ p, (p,l) ∈ C.primitive
  · obtain ⟨p,hp⟩ := h
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    have hlabel : l ∈ (C.stage i).labels := Or.inl ⟨(p,l),hi,rfl⟩
    have hsub : {p : MapClass | (p,l) ∈ C.primitive} ⊆
        {p : MapClass | (p,l) ∈ (C.stage i).primitive} := by
      intro q hq
      obtain ⟨j,hj⟩ := mem_iUnion.mp hq
      rcases le_total j i with hji|hij
      · exact C.monoPrimitive hji hj
      · by_contra hnot
        exact (C.mono i j hij).2.1 (q,l) hj hnot hlabel
    exact (mk_le_mk_of_subset hsub).trans_lt ((C.stage i).primitive_count l)
  · have hempty : {p : MapClass | (p,l) ∈ C.primitive} = ∅ := by
      ext p; exact ⟨fun hp => False.elim (h ⟨p,hp⟩),fun hp => False.elim hp⟩
    rw [hempty]
    simpa using Cardinal.aleph0_pos.trans aleph0_lt_splittingNumber

theorem small_count (l : Label) :
    #{s : Set ℕ | (s,l) ∈ C.small} < R0.splittingNumber := by
  by_cases h : ∃ A, (A,l) ∈ C.small
  · obtain ⟨A,hA⟩ := h
    obtain ⟨i,hi⟩ := mem_iUnion.mp hA
    have hlabel : l ∈ (C.stage i).labels := Or.inr ⟨(A,l),hi,rfl⟩
    have hsub : {A : Set ℕ | (A,l) ∈ C.small} ⊆
        {A : Set ℕ | (A,l) ∈ (C.stage i).small} := by
      intro B hB
      obtain ⟨j,hj⟩ := mem_iUnion.mp hB
      rcases le_total j i with hji|hij
      · exact C.monoSmall hji hj
      · by_contra hnot
        exact (C.mono i j hij).2.2 (B,l) hj hnot hlabel
    exact (mk_le_mk_of_subset hsub).trans_lt ((C.stage i).small_count l)
  · have hempty : {s : Set ℕ | (s,l) ∈ C.small} = ∅ := by
      ext A; exact ⟨fun hA => False.elim (h ⟨A,hA⟩),fun hA => False.elim hA⟩
    rw [hempty]
    simpa using Cardinal.aleph0_pos.trans aleph0_lt_splittingNumber

/-- Actual directed-union stage, preserving every field of the record. -/
def union : Stage E where
  P := C.P
  M := C.M
  compatible _ := rfl
  seeds := C.seeds
  seedInfinite := by
    intro A hA; obtain ⟨i,hi⟩ := mem_iUnion.mp hA
    exact (C.stage i).seedInfinite A hi
  seedInd := C.seed_independent
  primitive := C.primitive
  primitive_mem := by
    intro p l hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨i,(C.stage i).primitive_mem p l hi⟩
  primitive_carries := by
    intro p l hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    exact (C.stage i).primitive_carries p l hi
  generates := by
    intro p
    obtain ⟨i,hi⟩ := C.exists_contains p
    obtain ⟨l,hl,hprod⟩ := (C.stage i).generates ⟨p.val,hi⟩
    exact ⟨l,fun m hm => by
      obtain ⟨t,ht⟩ := hl m hm
      exact ⟨t,mem_iUnion.mpr ⟨i,ht⟩⟩,hprod⟩
  small := C.small
  small_ideal := by
    intro A l hA
    obtain ⟨i,hi⟩ := mem_iUnion.mp hA
    obtain ⟨F,hF,hFA,hcov⟩ := (C.stage i).small_ideal A l hi
    exact ⟨F,hF,hFA.trans (C.family_subset i),hcov⟩
  primitive_count := C.primitive_count
  small_count := C.small_count
  inverseBook := by
    intro A hA p
    obtain ⟨i,hi⟩ := mem_iUnion.mp hA
    obtain ⟨j,hj⟩ := C.exists_contains p
    let s := max i j
    let p' : (C.stage s).P := ⟨p.val,C.monoP (le_max_right _ _) hj⟩
    obtain ⟨D,hD,hcol,htail⟩ :=
      (C.stage s).inverseBook A (C.monoSeeds (le_max_left _ _) hi) p'
    rw [(C.stage s).compatible p'] at hD
    refine ⟨D,hD,?_,?_⟩
    · intro n
      rcases hcol n with h|⟨l,hl,hcarry⟩
      · exact Or.inl h
      · exact Or.inr ⟨l,mem_iUnion.mpr ⟨s,hl⟩,hcarry⟩
    · rcases htail with h|⟨l,hl,hcarry⟩
      · exact Or.inl h
      · exact Or.inr ⟨l,mem_iUnion.mpr ⟨s,hl⟩,hcarry⟩

theorem union_extends (i : ι) : C.union.Extends (C.stage i) := by
  refine ⟨fun p hp => mem_iUnion.mpr ⟨i,hp⟩,
    fun A hA => mem_iUnion.mpr ⟨i,hA⟩,
    fun r hr => mem_iUnion.mpr ⟨i,hr⟩,
    fun r hr => mem_iUnion.mpr ⟨i,hr⟩,?_⟩
  intro p q
  exact C.gcd_agrees i (C.embed i p) (C.embed i q) p.property q.property

theorem union_freshExtends (i : ι) : C.union.FreshExtends (C.stage i) := by
  refine ⟨C.union_extends i,?_,?_⟩
  · intro r hr hnot
    obtain ⟨j,hj⟩ := mem_iUnion.mp hr
    rcases le_total j i with hji|hij
    · exact False.elim (hnot (C.monoPrimitive hji hj))
    · exact (C.mono i j hij).2.1 r hj hnot
  · intro r hr hnot
    obtain ⟨j,hj⟩ := mem_iUnion.mp hr
    rcases le_total j i with hji|hij
    · exact False.elim (hnot (C.monoSmall hji hj))
    · exact (C.mono i j hij).2.2 r hj hnot

end StageChain
end
end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
