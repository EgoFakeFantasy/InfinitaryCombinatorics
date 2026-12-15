import InfinitaryCombinatorics.PCF.FloorSystemSeparation

/-!
# Uniformly growing width, witnessed by the same laws across all late heights
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {a : ℕ → ℕ} {N : ℕ} {Y : Ideal (Point δ)} {M : ℕ → Ideal (Point δ)}
  {b' : ℕ → Cardinal.{u}} {g' : ℕ → ℕ → Point δ} {A' : ℕ → Set (Point δ)}
  {F : Set (Point δ)} {β : Point δ}
  {x : ℕ → Point δ}
theorem EscapeLine.terminals (h : EscapeLine k B R i τ α V g x a) :
    StrictMono fun m => horizontalRow k 0 (g (x m)) :=
  strictMono_nat_of_lt_succ fun m => (h.advance m).trans (base_lt_horizontalRow k 0 _)

def LargeRow (k : Point δ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ))
    (R : Set (Point δ)) (i α : Point δ) (V : Point δ → Ideal (Point δ))
    (x : ℕ → Point δ) (a : ℕ → ℕ) (m n : ℕ) (s : Point δ) : Prop :=
  omegaStep^[m] (k i) ≤ k s ∧ finStep (k s) (n+1) < k α ∧
  HasTrueCofinality (frame (pairedRow k (fun _ => n)) (V (x m))) (length (finStep (k s) (n+1))) ∧
  ¬ OnSupport (rowArray k) (addressSlab k B R i (a m)) (finStep (k s) (n+1))

theorem EscapeLine.separate (h : EscapeLine k B R i τ α V g x a)
    (hk : ∀ j, ℵ₀ ≤ k j) (hm : w < m) (hn : a m ≤ n)
    (h₁ : LargeRow k B R i α V x a w n j) (h₂ : LargeRow k B R i α V x a m n l) :
    finStep (k j) (n+1) ≠ finStep (k l) (n+1) := by
  have hle := h.floors.monotone (Nat.succ_le_of_lt hm)
  have hs : (j,n+1) ∈ addressSlab k B R i (a m) :=
    ⟨n,hn,j,rfl,_,(h.step w).law.enlarge (terminalFloor_mono hle),h₁.2.2.1⟩
  intro he
  apply h₂.2.2.2
  rw [← he]
  exact subset_pcfClosure (rowArray_regular hk) _ hs

theorem EscapeLine.width (h : EscapeLine k B R i τ α V g x a)
    (hk : ∀ j, ℵ₀ ≤ k j) (N : ℕ) :
    ∃ p, ∀ n ≥ p, ∃ t : Fin N → Point δ,
      (∀ m, LargeRow k B R i α V x a m.val n (t m)) ∧
      Function.Injective (fun m => finStep (k (t m)) (n+1)) := by
  choose f hf using fun m : Fin N => (h.step m.val).rows
  obtain ⟨r,hr⟩ := (finite_range fun m : Fin N => max (f m) (a m.val)).bddAbove
  refine ⟨r,fun n hn => ?_⟩
  have hh (m : Fin N) : f m ≤ n ∧ a m.val ≤ n :=
    max_le_iff.mp ((hr (mem_range_self m)).trans hn)
  have aux (m : Fin N) : ∃ s, LargeRow k B R i α V x a m.val n s := by
    obtain ⟨s,hl,he,hs,hout⟩ := hf m n (hh m).1
    exact ⟨s,hl,he.trans_lt (h.step m.val).bounds.1,hs,hout⟩
  choose t ht using aux
  refine ⟨t,ht,fun m r he => ?_⟩
  rcases lt_trichotomy m.val r.val with hl|hl|hl
  · exact (h.separate hk hl (hh r).2 (ht m) (ht r) he).elim
  · exact Fin.ext hl
  exact (h.separate hk hl (hh m).2 (ht r) (ht m) he.symm).elim

end InfinitaryCombinatorics.PCF
