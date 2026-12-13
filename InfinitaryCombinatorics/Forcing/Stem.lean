import InfinitaryCombinatorics.Forcing.Completion

/-! Forcing by a finite stem and a finite family of ground requirements.
Only new digits have to meet the old requirements. Equal stems form
centered sets, independently of the digit test. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Stem
abbrev Prefix := Σ n : ℕ, Fin n → ℕ

/-- The parameter R determines the order. A digit a at n must satisfy
R (f n) a for all f in the old finite family. -/
def Poset (_R : ℕ → ℕ → Prop) := Prefix × Finset (ℕ → ℕ)

variable {R : ℕ → ℕ → Prop}

def stem (p : Poset R) : Prefix := Prod.fst p
def req (p : Poset R) : Finset (ℕ → ℕ) := Prod.snd p
def len (p : Poset R) := (stem p).1
def digit (p : Poset R) (n : ℕ) (hn : n < len p) := (stem p).2 ⟨n,hn⟩

def Extends (p q : Poset R) :=
  len q ≤ len p ∧ req q ⊆ req p ∧
    (∀ n (h : n < len q) (h' : n < len p), digit p n h' = digit q n h) ∧
    ∀ n, len q ≤ n → ∀ hn : n < len p, ∀ f ∈ req q, R (f n) (digit p n hn)

instance : Preorder (Poset R) where
  le := Extends
  le_refl p := ⟨le_rfl,Finset.Subset.refl _,fun _ _ _ => rfl,
    fun _ l h => (h.not_ge l).elim⟩
  le_trans p q r pq qr := by
    refine ⟨qr.1.trans pq.1,qr.2.1.trans pq.2.1,?_,?_⟩
    · intro n h h'
      exact (pq.2.2.1 n (h.trans_le qr.1) h').trans (qr.2.2.1 n h _)
    intro n l hn f hf
    rcases lt_or_ge n (len q) with h | h
    · rw [pq.2.2.1 n h hn]
      exact qr.2.2.2 n l h f hf
    exact pq.2.2.2 n h hn f (qr.2.1 hf)

instance : Nonempty (Poset R) := ⟨((⟨0,Fin.elim0⟩ : Prefix),∅)⟩

theorem centered (s : Prefix) : Centered {p : Poset R | stem p = s} := by
  classical
  intro F sub
  let t : Poset R := (s,F.biUnion req)
  refine ⟨t,fun p hp => ?_⟩
  have eq : stem p = stem t := sub hp
  have l : len p = len t := congrArg Sigma.fst eq
  refine ⟨l.le,fun _ h => Finset.mem_biUnion.mpr ⟨p,hp,h⟩,?_,fun n h hn => ?_⟩
  · intro n hn hn'
    have same (u v : Prefix) (e : u = v) (a : n < u.1) (b : n < v.1) :
        v.2 ⟨n,b⟩ = u.2 ⟨n,a⟩ := by subst v; rfl
    exact same _ _ eq hn hn'
  exact (hn.not_ge (l.ge.trans h)).elim

theorem sigmaCentered (R : ℕ → ℕ → Prop) : SigmaCentered (Poset R) := by
  haveI : Nonempty Prefix := ⟨⟨0,Fin.elim0⟩⟩
  obtain ⟨s,sur⟩ := exists_surjective_nat Prefix
  refine ⟨fun n => {p | stem p = s n},fun n => centered _,fun p => ?_⟩
  obtain ⟨n,hn⟩ := sur (stem p)
  exact ⟨n,hn.symm⟩

theorem ccc (R : ℕ → ℕ → Prop) : ChainCondition ℵ₁ (Completion (Poset R)) :=
  (sigmaCentered R).sigmaLinked.knaster.ccc.completion

theorem promise (p : Poset R) (f : ℕ → ℕ) : ∃ q ≤ p, f ∈ req q := by
  classical
  exact ⟨(stem p,insert f (req p)),⟨le_rfl,Finset.subset_insert _ _,fun _ _ _ => rfl,
    fun _ l h => (h.not_ge l).elim⟩,Finset.mem_insert_self _ _⟩

def Free (R : ℕ → ℕ → Prop) :=
  ∀ s : Finset ℕ, ∃ b, ∀ a ∈ s, R a b

theorem lengthen (p : Poset R) (k : ℕ) (g : ℕ → ℕ)
    (hg : ∀ n, ∀ f ∈ req p, R (f n) (g n)) :
    ∃ q ≤ p, k < len q ∧ ∀ n, len p ≤ n → ∀ h : n < len q, digit q n h = g n := by
  let s : Prefix := ⟨max (len p) (k+1),fun i =>
    if h : i.val < len p then digit p i.val h else g i.val⟩
  let q : Poset R := (s,req p)
  refine ⟨q,⟨le_max_left _ _,Finset.Subset.refl _,?_,?_⟩,(Nat.lt_succ_self k).trans_le (le_max_right (len p) (k+1)),?_⟩
  · intro n hn hn'
    exact dif_pos hn
  · intro n l hn f hf
    have eq : digit q n hn = g n := dif_neg (not_lt.mpr l)
    rw [eq]
    exact hg n f hf
  intro n l hn
  exact dif_neg (not_lt.mpr l)

theorem Free.lengthen (free : Free R) (p : Poset R) (k : ℕ) :
    ∃ q ≤ p, k < len q := by
  choose g hg using fun n => free ((req p).image (fun f => f n))
  obtain ⟨q,l,h,_⟩ := Stem.lengthen p k g (fun n f hf =>
    hg n _ (Finset.mem_image_of_mem _ hf))
  exact ⟨q,l,h⟩

end Stem

end InfinitaryCombinatorics.Forcing
