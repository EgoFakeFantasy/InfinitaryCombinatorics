import InfinitaryCombinatorics.MAD.PlusTree

/-!
# Miller preservation gives the ⁺-Ramsey property

Guzmán, *There is a ⁺-Ramsey MAD family*, Proposition 12 and
Corollary 13. We work entirely on countable skeletons via the established
Miller trace test. The fusion keeps infinitely many *different* old
members, not just many visits to a single row.
-/
namespace InfinitaryCombinatorics.MADTheory.PlusRamsey
open Set Cardinal SetIdeal Invariants Forcing Forcing.MadMiller

variable {A : Set (Set ℕ)} {S : Set (List ℕ)} {g : List ℕ → List ℕ}
  {F : Set (Set ℕ)} {a : Set ℕ}

theorem grows (h : Separated g) (s : List ℕ) : s.length ≤ (g s).length := by
  induction s with
  | nil => exact Nat.zero_le _
  | cons i s ih =>
    obtain ⟨d,_,e⟩ := h s
    exact (Nat.succ_le_succ ih).trans (e i).length_le

private theorem shift (t : List ℕ) : Separated (fun s => s ++ t) :=
  fun _ => ⟨id,Function.injective_id,fun _ => List.suffix_refl _⟩

/-- Arbitrarily high values, uniformly on all sufficiently deep nodes.
Counting repeated occurrences of a bounded set would not suffice. -/
def Frequent (g : List ℕ → List ℕ) (a : Set ℕ) : Prop :=
  ∀ n : ℕ, ∃ N : ℕ, ∀ s : List ℕ, N ≤ s.length → ∃ k ∈ a, n ≤ k ∧ k ∈ g s

theorem Frequent.comp {f : List ℕ → List ℕ} (h : Frequent g a) (hf : Separated f) :
    Frequent (g ∘ f) a := by
  intro n
  obtain ⟨N,H⟩ := h n
  exact ⟨N,fun s l => H _ (l.trans (grows hf s))⟩

/-- Thin the next directions to avoid an arbitrary old small set.
Removing a finite number of bad levels first is essential. -/
private theorem thin (hS : Regular A S) (inside : ∀ s, g s ∈ S) (hg : Separated g)
    {B : Set ℕ} (small : InIdeal A B) :
    ∃ f : List ℕ → List ℕ, Separated f ∧
      ∃ k : List ℕ → ℕ, ∀ s, s ≠ [] →
        k s ∈ g (f s) ∧ k s ∉ B ∧ s.length ≤ k s := by
  classical
  obtain ⟨N,hN⟩ := hS.escape B small
  let t := List.replicate N 0
  let h := fun s : List ℕ => s ++ t
  let v := g ∘ h
  have hv := hg.comp (shift t)
  have step (s : List ℕ) :
      ∃ e d : ℕ → ℕ, Function.Injective e ∧
        ∀ i, d i :: v s <:+ v (e i :: s) ∧ d i ∉ B ∧ s.length + 1 ≤ d i := by
    obtain ⟨D,iD,L⟩ := hv s
    have large : N ≤ (v s).length :=
      (show N ≤ (h s).length by simp [h,t]).trans (grows hg _)
    have exc := hN (v s) (inside _) large
    let U := ({n | n :: v s ∈ S} ∩ B) ∪ Iio (s.length+1)
    have fin : U.Finite := exc.union (finite_lt_nat _)
    let Y := (univ : Set ℕ) \ D ⁻¹' U
    have hi : Y.Infinite := infinite_univ.diff (fin.preimage iD.injOn)
    let e := hi.natEmbedding Y
    refine ⟨fun i => (e i).val,fun i => D (e i).val,
      Subtype.val_injective.comp e.injective,fun i => ⟨L _,?_,?_⟩⟩
    · exact fun m => (e i).property.2 (Or.inl ⟨hS.down (inside _) (L _),m⟩)
    · exact le_of_not_gt fun l => (e i).property.2 (Or.inr l)
  choose e d inj ls using step
  let u : List ℕ → List ℕ := List.rec (motive := fun _ => List ℕ) []
    (fun i _ s => e s i :: s)
  have hu : Separated u := fun s => ⟨e (u s),inj _,fun i => List.suffix_refl _⟩
  let k : List ℕ → ℕ := List.rec (motive := fun _ => ℕ) 0 (fun i s _ => d (u s) i)
  refine ⟨h ∘ u,(shift t).comp hu,k,?_⟩
  intro s ne
  cases s with
  | nil => exact (ne rfl).elim
  | cons i s =>
    have p := ls (u s) i
    exact ⟨p.1.subset (List.mem_cons_self ..),p.2.1,(Nat.succ_le_succ (grows hu s)).trans p.2.2⟩

private theorem shallow {W : Set (List ℕ)} {n : ℕ}
    (h : ∀ s ∈ W, s.length ≤ n) : trace.Small (· ∈ W) := by
  refine ⟨fun _ => 0,fun x hh => ?_⟩
  obtain ⟨i,l,m⟩ := hh (n+1)
  have g := h _ m
  rw [path_length] at g
  exact (l.not_gt (Nat.lt_succ_of_le g)).elim

/-- One new member can be made frequent while preserving all earlier
promises. The quantified witness is a member, not an ideal-small set. -/
theorem new_row (hS : Regular A S) (resist : ¬ Katetov (generatedIdeal A) trace)
    (inside : ∀ s, g s ∈ S) (hg : Separated g) (hF : F.Finite) (sub : F ⊆ A) :
    ∃ a ∈ A, a ∉ F ∧ ∃ f, Separated f ∧ Frequent (g ∘ f) a := by
  classical
  let B := ⋃ a ∈ F, a
  have hb : InIdeal A B := ⟨F,hF,sub,almostSubset_of_subset Subset.rfl⟩
  obtain ⟨v,hv,k,hk⟩ := thin hS inside hg hb
  have pos : ∃ a ∈ A, Positive trace (k ⁻¹' a) := by
    by_contra! small
    refine resist ⟨k,katetovMap_generated_iff.mpr ⟨fun n => shallow (n := n) ?_,?_⟩⟩
    · intro s eq
      by_cases e : s = []
      · simp [e]
      exact (show k s = n from eq) ▸ (hk s e).2.2
    · exact fun a ha => of_not_not (small a ha)
  obtain ⟨a,ha,pa⟩ := pos
  have fresh : a ∉ F := by
    intro old
    refine pa (shallow (n := 0) ?_)
    intro s hs
    by_cases e : s = []
    · simp [e]
    exact ((hk s e).2.1 (mem_iUnion₂.mpr ⟨a,old,hs⟩)).elim
  obtain ⟨e,he,marks⟩ := marked_of_positive pa
  refine ⟨a,ha,fresh,v ∘ e,hv.comp he,fun n => ⟨n+1,fun s l => ?_⟩⟩
  obtain ⟨t,leT,len,mem⟩ := marks s
  have ne : t ≠ [] := by intro eq; rw [eq,List.length_nil] at len; omega
  obtain ⟨m,_,b⟩ := hk t ne
  exact ⟨k t,mem,by omega,((hg.comp hv).mono leT).subset m⟩

private structure Plan (A : Set (Set ℕ)) (S : Set (List ℕ)) where
  rows : Set (Set ℕ)
  fin : rows.Finite
  mem : rows ⊆ A
  tree : List ℕ → List ℕ
  inside : ∀ s, tree s ∈ S
  split : Separated tree
  meet : ∀ a ∈ rows, Frequent tree a

private noncomputable def Plan.start (h : Regular A S) : Plan A S := by
  classical
  let d (s : S) := (h.infinite s.val s.property).natEmbedding _
  let u : List ℕ → S := List.rec (motive := fun _ => S) ⟨[],h.root⟩
    (fun i _ s => ⟨(d s i).val :: s.val,(d s i).property⟩)
  exact ⟨∅,finite_empty,empty_subset _,fun s => (u s).val,fun s => (u s).property,
    fun s => ⟨fun i => (d (u s) i).val,Subtype.val_injective.comp (d (u s)).injective,
      fun _ => List.suffix_refl _⟩,fun _ h => False.elim h⟩

private theorem Plan.step (p : Plan A S) (hS : Regular A S)
    (resist : ¬ Katetov (generatedIdeal A) trace) (n : ℕ) :
    ∃ q : Plan A S, p.rows ⊂ q.rows ∧ p.tree [] <:+ q.tree [] ∧ n ≤ (q.tree []).length ∧
      ∀ a ∈ p.rows, ∃ k ∈ a, n ≤ k ∧ k ∈ q.tree [] := by
  classical
  obtain ⟨a,ha,hn,f,hf,t⟩ := new_row hS resist p.inside p.split p.fin p.mem
  have hit (b : p.rows) := ((p.meet _ b.property).comp hf) n
  choose N hN using hit
  haveI := p.fin.to_subtype
  obtain ⟨m,hm⟩ := (finite_range N).bddAbove
  let r := List.replicate (max m n) 0
  let w (s : List ℕ) := s ++ r
  let g := p.tree ∘ f
  have sep : Separated g := p.split.comp hf
  have lr : r.length = max m n := by simp [r]
  have meet (b) (hb : b ∈ insert a p.rows) : Frequent (g ∘ w) b := by
    rcases hb with rfl|hb
    · exact t.comp (shift r)
    exact ((p.meet b hb).comp hf).comp (shift r)
  refine ⟨⟨insert a p.rows,p.fin.insert _,insert_subset ha p.mem,_,fun _ => p.inside _,
    sep.comp (shift r),meet⟩,⟨subset_insert _ _,fun l => hn (l (mem_insert _ _))⟩,?_,?_,?_⟩
  · exact p.split.mono (show [] <:+ f r from List.nil_suffix)
  · exact (show n ≤ r.length by rw [lr]; exact le_max_right _ _).trans (grows sep r)
  intro b hb
  exact hN ⟨b,hb⟩ r ((hm (mem_range_self _)).trans (by rw [lr]; exact le_max_left _ _))

/-- Read the limit of a chain of words along the physical coordinates.
The initial word can have any length. -/
theorem read {v : ℕ → List ℕ}
    (mono : ∀ n, v n <:+ v (n+1)) (long : ∀ n, n ≤ (v n).length) :
    ∃ x : ℕ → ℕ, (∀ n, path x n <:+ v n) ∧ ∀ n, v n = path x (v n).length := by
  have chain (i j : ℕ) (l : i ≤ j) : v i <:+ v j := by
    induction j,l using Nat.le_induction with
    | base => exact List.suffix_refl _
    | succ n _ ih => exact ih.trans (mono n)
  have uniq {s t u : List ℕ} (l : s <:+ u) (r : t <:+ u) (len : s.length = t.length) :
      s = t := by
    rcases List.suffix_or_suffix_of_suffix l r with h|h
    · exact h.eq_of_length len
    exact (h.eq_of_length len.symm).symm
  have next (n : ℕ) : ∃ i t, i :: t <:+ v (n+1) ∧ t.length = n := by
    let b := v (n+1)
    let w := b.drop (b.length - (n+1))
    have len : w.length = n+1 := by
      unfold w
      rw [List.length_drop]
      exact Nat.sub_sub_self (long _)
    obtain ⟨i,t,eq⟩ := List.exists_cons_of_ne_nil (show w ≠ [] by intro h; simp [h] at len)
    exact ⟨i,t,eq ▸ (show w <:+ b from List.drop_suffix _ _),by simpa [eq] using len⟩
  choose x t hx len using next
  have tip (n : ℕ) : path x n <:+ v n := by
    induction n with
    | zero => exact List.nil_suffix
    | succ n ih =>
      have e := uniq (ih.trans (mono n)) ((List.suffix_cons _ _).trans (hx n))
        ((path_length _ _).trans (len n).symm)
      rw [path,e]
      exact hx _
  exact ⟨x,tip,fun n => uniq (chain _ _ (long n)) (tip _) (path_length _ _).symm⟩

theorem on_path (x : ℕ → ℕ) {n k : ℕ} (h : k ∈ path x n) : k ∈ range x := by
  induction n with
  | zero => exact False.elim (List.not_mem_nil h)
  | succ n ih =>
    rw [path,List.mem_cons] at h
    exact h.elim (fun e => ⟨n,e.symm⟩) ih

theorem branch (hA : ADFamily A) (hS : Regular A S)
    (resist : ¬ Katetov (generatedIdeal A) trace) :
    ∃ x : ℕ → ℕ, (∀ n, path x n ∈ S) ∧ ¬ InIdeal A (range x) := by
  classical
  choose next prop using fun (n : ℕ) (p : Plan A S) => p.step hS resist (n+1)
  let q : ℕ → Plan A S := Nat.rec (motive := fun _ => Plan A S) (Plan.start hS) next
  let v := fun n => (q n).tree []
  let rows := fun n => (q n).rows
  have strict : StrictMono rows := strictMono_nat_of_lt_succ (fun n => (prop n (q n)).1)
  have long (n : ℕ) : n ≤ (v n).length := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ n => exact (prop n (q n)).2.2.1
  obtain ⟨x,tip,eq⟩ := read (v := v) (fun n => (prop n (q n)).2.1) long
  refine ⟨x,fun n => hS.down ((q n).inside _) (tip n),fun small => ?_⟩
  have covered (n) : rows n ⊆ traces A (range x) := by
    intro b hb
    refine ⟨(q n).mem hb,fun fin => ?_⟩
    obtain ⟨m,hm⟩ := fin.bddAbove
    let i := max n m
    obtain ⟨k,hk,l,mem⟩ := (prop i (q i)).2.2.2 b (strict.monotone (le_max_left n m) hb)
    have h : k ∈ v (i+1) := mem
    rw [eq (i+1)] at h
    exact l.not_gt (Nat.lt_succ_of_le ((hm (show k ∈ range x ∩ b from ⟨on_path x h,hk⟩)).trans
      (le_max_right n m)))
  exact (infinite_range_of_injective strict.injective)
    ((ideal_traces_finite hA small).powerset.subset (by rintro _ ⟨n,rfl⟩; exact covered n))

/-- Guzmán, Proposition 12: one-step Miller indestructibility suffices.
This uses actual Boolean names, without an iteration assumption. -/
theorem of_miller (hA : MAD A)
    (preserve : ∀ w : ℕ → MadMiller.Algebra, InfiniteName w →
      (⨅ a : A, finiteOn w a.val) = ⊥) : PlusRamsey A := by
  refine ⟨hA.1.2,fun T hT => ?_⟩
  obtain ⟨S,st,r,-⟩ := regular_subtree hA hT
  obtain ⟨x,hx,h⟩ := branch hA.1.2 r ((mad_iff_trace hA).mp preserve)
  exact ⟨x,fun n => st (hx n),h⟩

theorem of_tight (h : Tight A) : PlusRamsey A :=
  of_miller h.weaklyTight.mad fun _ => preserves_tight h

/-- Hrušák's small-MAD theorem (Guzmán, Corollary 13). -/
theorem of_lt_d (h : MAD A) (l : #A < dominatingNumber) : PlusRamsey A :=
  of_miller h fun _ => preserves_small h l

theorem exists_of_a_lt_d (h : almostDisjointnessNumber < dominatingNumber) :
    ∃ A : Set (Set ℕ), MAD A ∧ #A = almostDisjointnessNumber ∧ PlusRamsey A := by
  obtain ⟨A,hA,e⟩ := exists_minimum_mad_nat
  exact ⟨A,hA,e,of_lt_d hA (e.trans_lt h)⟩

end InfinitaryCombinatorics.MADTheory.PlusRamsey
