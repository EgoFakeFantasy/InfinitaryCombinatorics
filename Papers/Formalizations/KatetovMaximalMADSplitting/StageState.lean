import Formalizations.KatetovMaximalMADSplitting.LedgerJobs
import Formalizations.KatetovMaximalMADSplitting.SparseSelection

namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set Cardinal MADTheory SetIdeal

/-- The actual recursive state. The ledger stores labels in the fixed
splitting tree, using concrete map classes rather than stage-local types. -/
structure Stage (E : SIndex → Set ℕ) where
  P : Submonoid MapClass
  M : MapSystem P
  compatible : ∀ p : P, M.repr p = p.val.repr
  seeds : Set (Set ℕ)
  seedInfinite : ∀ A ∈ seeds, A.Infinite
  seedInd : SeedIndependent M seeds
  primitive : Set (MapClass × Label)
  primitive_mem : ∀ p l, (p,l) ∈ primitive → p ∈ P
  primitive_carries : ∀ p l, (p,l) ∈ primitive → l.Carries E (range p.repr)
  generates : ∀ p : P, ∃ l : List MapClass,
    (∀ m ∈ l, ∃ t, (m,t) ∈ primitive) ∧ l.prod = p.val
  small : Set (Set ℕ × Label)
  small_ideal : ∀ C l, (C,l) ∈ small → InIdeal (ReducedFamily M seeds) C
  primitive_count : ∀ l, #{p : MapClass | (p,l) ∈ primitive} < R0.splittingNumber
  small_count : ∀ l, #{C : Set ℕ | (C,l) ∈ small} < R0.splittingNumber
  inverseBook : ∀ A ∈ seeds, ∀ p : P,
    ∃ C : ℕ → Set ℕ, SetEqFin (M.repr p ⁻¹' A) (⋃ n,C n) ∧
      (∀ n, C n = ∅ ∨ ∃ l, (C n,l) ∈ small ∧ l.Carries E (C n)) ∧
      ((∃ N, ∀ n ≥ N, C n = ∅) ∨
        ∃ l, ((⋃ n,C n),l) ∈ small ∧ l.TailCarries E C)

variable {E : SIndex → Set ℕ}

def Stage.family (a : Stage E) : Set (Set ℕ) := ReducedFamily a.M a.seeds

def Stage.labels (a : Stage E) : Set Label := Prod.snd '' a.primitive ∪ Prod.snd '' a.small

def Stage.Small (a : Stage E) : Prop :=
  #a.P < 𝔠 ∧ #a.seeds < 𝔠 ∧ #a.primitive < 𝔠 ∧ #a.small < 𝔠

def Stage.CardLE (a : Stage E) (κ : Cardinal) : Prop :=
  #a.P ≤ κ ∧ #a.seeds ≤ κ ∧ #a.primitive ≤ κ ∧ #a.small ≤ κ

def Stage.Extends (b a : Stage E) : Prop :=
  ∃ h : a.P ≤ b.P, a.seeds ⊆ b.seeds ∧ a.primitive ⊆ b.primitive ∧ a.small ⊆ b.small ∧
    (∀ p q : a.P, (b.M.gcd ⟨p.val,h p.property⟩ ⟨q.val,h q.property⟩).val =
      (a.M.gcd p q).val)

/-- The verified step API, used by the continuum recursion. The target map
is genuinely new in a set extension; a row extension directly adds a seed. -/
def Stage.FreshExtends (b a : Stage E) : Prop :=
  b.Extends a ∧ (∀ r ∈ b.primitive, r ∉ a.primitive → r.2 ∉ a.labels) ∧
    (∀ r ∈ b.small, r ∉ a.small → r.2 ∉ a.labels)

def Stage.SetStep (a b : Stage E) (X : Set ℕ) : Prop :=
  b.FreshExtends a ∧ ∃ g : MapClass, g ∈ b.P ∧ g ∉ a.P ∧ AlmostSubset (range g.repr) X

def Stage.RowStep (a b : Stage E) (X : ℕ → Set ℕ) : Prop :=
  b.FreshExtends a ∧ ∃ B ∈ b.seeds, {n | (X n ∩ B).Infinite}.Infinite

theorem Stage.extends_refl (a : Stage E) : a.Extends a :=
  ⟨le_rfl,Subset.rfl,Subset.rfl,Subset.rfl,fun _ _ => rfl⟩

theorem Stage.extends_trans {a b c : Stage E} (hb : b.Extends a) (hc : c.Extends b) :
    c.Extends a := by
  obtain ⟨hP,hS,hR,hC,hg⟩ := hb
  obtain ⟨hP',hS',hR',hC',hg'⟩ := hc
  refine ⟨hP.trans hP',hS.trans hS',hR.trans hR',hC.trans hC',?_⟩
  intro p q
  exact (hg' ⟨p.val,hP p.property⟩ ⟨q.val,hP q.property⟩).trans (hg p q)

theorem Stage.family_mono {a b : Stage E} (h : b.Extends a) : a.family ⊆ b.family := by
  obtain ⟨hP,hS,_,_,hg⟩ := h
  rintro _ ⟨hi,p,q,A,hA,hr,rfl⟩
  let p' : b.P := ⟨p.val,hP p.property⟩
  let q' : b.P := ⟨q.val,hP q.property⟩
  have hr' : Reduced b.M p' q' := Subtype.ext (by rw [hg p q,show a.M.gcd p q = 1 from hr]; rfl)
  have he : ReducedImage b.M p' q' A = ReducedImage a.M p q A := by
    simp only [ReducedImage,a.compatible,b.compatible,p',q']
  exact ⟨hi,p',q',A,hS hA,hr',he.symm⟩

theorem Stage.ideal_mono {a b : Stage E} (h : b.Extends a) {X : Set ℕ}
    (hX : InIdeal a.family X) : InIdeal b.family X := by
  obtain ⟨F,hF,hFA,hcov⟩ := hX
  exact ⟨F,hF,hFA.trans (Stage.family_mono h),hcov⟩

theorem Stage.labels_small {a : Stage E} (h : a.Small) : #a.labels < 𝔠 := by
  obtain ⟨_,_,hp,hs⟩ := h
  apply (mk_union_le _ _).trans_lt
  have h₁ : #(Prod.snd '' a.primitive) ≤ #a.primitive := mk_image_le
  have h₂ : #(Prod.snd '' a.small) ≤ #a.small := mk_image_le
  exact (add_le_add h₁ h₂).trans_lt (Cardinal.add_lt_of_lt aleph0_le_continuum hp hs)


theorem Stage.labels_mono {a b : Stage E} (h : b.Extends a) : a.labels ⊆ b.labels := by
  obtain ⟨_,_,hp,hs,_⟩ := h
  exact union_subset_union (image_mono hp) (image_mono hs)

theorem Stage.freshExtends_refl (a : Stage E) : a.FreshExtends a :=
  ⟨a.extends_refl,fun _ h h' => False.elim (h' h),fun _ h h' => False.elim (h' h)⟩

theorem Stage.freshExtends_trans {a b c : Stage E} (hb : b.FreshExtends a) (hc : c.FreshExtends b) :
    c.FreshExtends a := by
  refine ⟨Stage.extends_trans hb.1 hc.1,?_,?_⟩
  · intro r hr hn
    by_cases h : r ∈ b.primitive
    · exact hb.2.1 r h hn
    · exact fun he => hc.2.1 r hr h (Stage.labels_mono hb.1 he)
  · intro r hr hn
    by_cases h : r ∈ b.small
    · exact hb.2.2 r h hn
    · exact fun he => hc.2.2 r hr h (Stage.labels_mono hb.1 he)

end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
