import InfinitaryCombinatorics.MAD.PositiveDiagonal
import InfinitaryCombinatorics.Invariants.PatternPacking

/-! Block splitting from an unbounded family and a splitting family.
The endpoints are the same iterates used in the category calculations. -/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants
variable {A B : Set (Set ℕ)} {s : Set ℕ}

open Invariants.Cichon

def blocks (f : ℕ → ℕ) (s : Set ℕ) : Set ℕ :=
  {m | ∃ k ∈ s, stop f 0 k ≤ m ∧ m < stop f 0 (k+1)}

theorem wide_blocks {f g : ℕ → ℕ}
    (h : ¬ EventuallyLE f (fun n => stop g 0 (2*n+1))) :
    {k | g (stop f 0 k) < stop f 0 (k+1)}.Infinite := by
  intro hf
  obtain ⟨N,hN⟩ := hf.bddAbove
  let r := stop f 0 (N+1)
  have bound (k : ℕ) : stop f 0 (N+1+k) ≤ stop g 0 (r+k) := by
    induction k with
    | zero => exact (stop_lt g 0).id_le r
    | succ k ih =>
      have le : stop f 0 (N+1+k+1) ≤ g (stop f 0 (N+1+k)) :=
        le_of_not_gt (fun e => (show ¬ N+1+k ≤ N by omega) (hN e))
      rw [← Nat.add_assoc,← Nat.add_assoc]
      change _ ≤ hull g (stop g 0 (r+k)) + 1
      exact le.trans ((le_hull g ih).trans (Nat.le_succ _))
  apply h
  refine ⟨r,fun n hn => ?_⟩
  calc
    f n ≤ hull f (stop f 0 n) := le_hull _ ((stop_lt f 0).id_le n)
    _ ≤ stop f 0 (n+1) := by rw [stop]; exact Nat.le_succ _
    _ ≤ stop f 0 (N+1+n) := (stop_lt f 0).monotone (by omega)
    _ ≤ stop g 0 (r+n) := bound n
    _ ≤ stop g 0 (2*n+1) := (stop_lt g 0).monotone (by omega)

theorem block_split {U : Set (ℕ → ℕ)} {S : Set (Set ℕ)}
    (hu : ¬ ∃ g, ∀ f ∈ U, EventuallyLE f g) (hs : R0.Splitting S) :
    OmegaSplitting (range fun p : U × S => blocks p.1.val p.2.val) := by
  classical
  intro B hB
  choose d hd using fun n => infinite_tail_point (hB n)
  obtain ⟨g,hg⟩ := countable_functions_bounded (countable_range d)
  have ex : ∃ f ∈ U, ¬ EventuallyLE f (fun n => stop g 0 (2*n+1)) := by
    by_contra! h
    exact hu ⟨_,h⟩
  obtain ⟨f,hf,h⟩ := ex
  obtain ⟨s,hs',hs0,hs1⟩ := hs _ (wide_blocks h)
  refine ⟨_,mem_range_self (⟨⟨f,hf⟩,⟨s,hs'⟩⟩ : U × S),fun n => ?_⟩
  obtain ⟨M,hM⟩ := hg _ (mem_range_self n)
  let t := stop f 0
  have mono : StrictMono t := stop_lt f 0
  have hit (k : ℕ) (hk : M ≤ k) (e : g (t k) < t (k+1)) :
      ∃ x ∈ B n, k ≤ x ∧ (x ∈ blocks f s ↔ k ∈ s) := by
    obtain ⟨hb,hl⟩ := hd n (t k)
    have hr := (hM _ (hk.trans (mono.id_le k))).trans_lt e
    refine ⟨_,hb,(mono.id_le k).trans hl,?_,fun h => ⟨k,h,hl,hr⟩⟩
    rintro ⟨j,hj,hlo,hhi⟩
    have h1 := mono.lt_iff_lt.mp (hl.trans_lt hhi)
    have h2 := mono.lt_iff_lt.mp (hlo.trans_lt hr)
    rwa [show k = j by omega]
  constructor
  · intro he
    obtain ⟨m,hm⟩ := he.bddAbove
    obtain ⟨k,hk,hl⟩ := infinite_tail_point hs0 (M+m+1)
    obtain ⟨x,hx,hle,he'⟩ := hit k (by omega) hk.1
    have := hm (show x ∈ B n ∩ blocks f s from ⟨hx,he'.mpr hk.2⟩)
    omega
  · intro he
    obtain ⟨m,hm⟩ := he.bddAbove
    obtain ⟨k,hk,hl⟩ := infinite_tail_point hs1 (M+m+1)
    obtain ⟨x,hx,hle,he'⟩ := hit k (by omega) hk.1
    have := hm (show x ∈ B n \ blocks f s from ⟨hx,fun h' => hk.2 (he'.mp h')⟩)
    omega

theorem omegaSplitting_le_max :
    omegaSplittingNumber ≤ max boundingNumber R0.splittingNumber := by
  obtain ⟨U,hu,he⟩ := (show boundingNumber ∈ unboundedCardinals from
    csInf_mem unboundedCardinals_nonempty)
  obtain ⟨S,hs,hg⟩ := R0.exists_minimal_splitting
  have h : omegaSplittingNumber ≤ #(range fun p : U × S => blocks p.1.val p.2.val) :=
    csInf_le' ⟨_,block_split hu hs,rfl⟩
  apply (h.trans mk_range_le).trans
  rw [mk_prod,lift_id,lift_id,he,hg,mul_eq_max aleph0_lt_boundingNumber.le
    aleph0_lt_splittingNumber.le]

end InfinitaryCombinatorics.MADTheory
