import InfinitaryCombinatorics.Forcing.CohenLocalization

/-! Localization forcing for an arbitrary width tending to infinity.
Use the presentation with enough room at every future coordinate for
two copies of the side condition. No monotonicity of the width is
assumed. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Localizer

abbrev Prefix (h : ℕ → ℕ) := Σ n : ℕ, ∀ i : Fin n, NatSlot h i.val

def Grows (h : ℕ → ℕ) := ∀ m : ℕ, ∃ k, ∀ n ≥ k, m < h n

def Poset (h : ℕ → ℕ) :=
  {z : Prefix h × Finset (ℕ → ℕ) // ∀ n ≥ z.1.1, 2 * z.2.card ≤ h n}

variable {h : ℕ → ℕ}

def stem (p : Poset h) : Prefix h := p.val.1
def req (p : Poset h) : Finset (ℕ → ℕ) := p.val.2
def len (p : Poset h) := (stem p).1
def digit (p : Poset h) (n : ℕ) (hn : n < len p) : NatSlot h n := (stem p).2 ⟨n,hn⟩

def Extends (p q : Poset h) :=
  len q ≤ len p ∧ req q ⊆ req p ∧
    (∀ n (hn : n < len q) (hn' : n < len p), digit p n hn' = digit q n hn) ∧
    ∀ n, len q ≤ n → ∀ hn : n < len p, ∀ f ∈ req q, f n ∈ (digit p n hn).val

instance : Preorder (Poset h) where
  le := Extends
  le_refl p := ⟨le_rfl,Finset.Subset.refl _,fun _ _ _ => rfl,
    fun _ l hn => (hn.not_ge l).elim⟩
  le_trans p q r pq qr := by
    refine ⟨qr.1.trans pq.1,qr.2.1.trans pq.2.1,?_,?_⟩
    · intro n a b
      exact (pq.2.2.1 n (a.trans_le qr.1) b).trans (qr.2.2.1 n a _)
    intro n l hn f hf
    rcases lt_or_ge n (len q) with a | a
    · rw [pq.2.2.1 n a hn]
      exact qr.2.2.2 n l a f hf
    exact pq.2.2.2 n a hn f (qr.2.1 hf)

instance : Nonempty (Poset h) :=
  ⟨⟨(⟨0,fun i => Fin.elim0 i⟩,∅),by simp⟩⟩

/-- Extend a common prefix to meet the current obligations F. Enforce
the reserve only at the new length, where another finite list G
can be added without constraining earlier digits. -/
theorem extend (grow : Grows h) (s : Prefix h) (F G : Finset (ℕ → ℕ))
    (fit : ∀ n ≥ s.1, F.card ≤ h n) (k : ℕ) :
    ∃ t : Poset h, k < len t ∧ G ⊆ req t ∧
      ∀ p : Poset h, stem p = s → req p ⊆ F → t ≤ p := by
  classical
  obtain ⟨j,hj⟩ := grow (2 * (F ∪ G).card)
  let N := max s.1 (max j (k+1))
  let x (i : Fin N) : NatSlot h i.val :=
    if old : i.val < s.1 then s.2 ⟨i.val,old⟩
    else ⟨F.image (fun f => f i.val),Finset.card_image_le.trans (fit _ (not_lt.mp old))⟩
  have jN : j ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  let t : Poset h := ⟨(⟨N,x⟩,F ∪ G),fun n hn => (hj _ (jN.trans hn)).le⟩
  refine ⟨t,(Nat.lt_succ_self k).trans_le
    ((le_max_right _ _).trans (le_max_right _ _)),Finset.subset_union_right,?_⟩
  intro p e sub
  have lenEq : len p = s.1 := congrArg Sigma.fst e
  refine ⟨lenEq.le.trans (le_max_left _ _),sub.trans Finset.subset_union_left,?_,?_⟩
  · intro n hn hn'
    change x ⟨n,hn'⟩ = digit p n hn
    have old : n < s.1 := hn.trans_eq lenEq
    have same (u v : Prefix h) (eq : u = v) (a : n < u.1) (b : n < v.1) :
        v.2 ⟨n,b⟩ = u.2 ⟨n,a⟩ := by subst v; rfl
    exact (dif_pos old).trans (same _ _ e hn old)
  intro n l hn f hf
  change f n ∈ (x ⟨n,hn⟩).val
  have ge : s.1 ≤ n := lenEq.ge.trans l
  unfold x
  rw [dif_neg (not_lt.mpr ge)]
  exact Finset.mem_image_of_mem _ (sub hf)

theorem dense (grow : Grows h) (p : Poset h) (k : ℕ) (f : ℕ → ℕ) :
    ∃ t ≤ p, k < len t ∧ f ∈ req t := by
  obtain ⟨t,l,sub,e⟩ := extend grow (stem p) (req p) {f}
    (fun n hn => (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (p.property n hn)) k
  exact ⟨t,e p rfl (Finset.Subset.refl _),l,sub (Finset.mem_singleton_self _)⟩

theorem linked (grow : Grows h) (s : Prefix h) : Linked {p : Poset h | stem p = s} := by
  classical
  intro p hp q hq _
  have bound (r : Poset h) (e : stem r = s) (n) (hn : s.1 ≤ n) :
      2 * (req r).card ≤ h n := r.property n ((congrArg Sigma.fst e).le.trans hn)
  have fit (n) (hn : s.1 ≤ n) : (req p ∪ req q).card ≤ h n := by
    have a := bound p hp n hn
    have b := bound q hq n hn
    exact (Finset.card_union_le _ _).trans (by omega)
  obtain ⟨t,_,_,e⟩ := extend grow s _ ∅ fit 0
  exact ⟨t,e p hp Finset.subset_union_left,e q hq Finset.subset_union_right⟩

theorem sigmaLinked (grow : Grows h) : SigmaLinked (Poset h) := by
  letI : Nonempty (Prefix h) := ⟨⟨0,fun i => Fin.elim0 i⟩⟩
  obtain ⟨s,onto⟩ := exists_surjective_nat (Prefix h)
  refine ⟨fun n => {p | stem p = s n},fun _ => linked grow _,fun p => ?_⟩
  obtain ⟨n,e⟩ := onto (stem p)
  exact ⟨n,e.symm⟩

end Localizer

end InfinitaryCombinatorics.Forcing
