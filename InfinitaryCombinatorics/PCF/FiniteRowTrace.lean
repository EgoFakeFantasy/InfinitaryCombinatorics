import InfinitaryCombinatorics.PCF.GeneratorCompression
import InfinitaryCombinatorics.PCF.OmegaLimitClub

/-!
# Preserving one actual label on every infinite set of finite rows

In the setting of Gitik–Schindler–Shelah, Sh:805, Theorem 2.7,
we do not identify the tcf of any product modulo the bounded ideal.
We use the stipulated global row labels, which need not belong to
the original club.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {μ τ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)}

/-- One cardinal can occur at only boundedly many finite successor
heights, even if the bases vary. -/
theorem bounded_finStep_height (τ : Cardinal.{u}) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ κ : Cardinal.{u}, finStep κ (n+1) ≠ τ := by
  induction τ using Cardinal.lt_wf.induction with
  | h τ ih =>
    by_cases hx : ∃ ρ : Cardinal.{u}, Order.succ ρ = τ
    · obtain ⟨ρ,rfl⟩ := hx
      obtain ⟨m,hm⟩ := ih ρ (Order.lt_succ ρ)
      refine ⟨m+1,fun n hn κ he => ?_⟩
      cases n with
      | zero => exact (Nat.not_succ_le_zero _ hn).elim
      | succ r =>
        apply hm r (Nat.le_of_succ_le_succ hn) κ
        rw [finStep_succ] at he
        exact Order.succ_injective he
    exact ⟨0,fun n _ κ he => hx ⟨finStep κ n,(finStep_succ κ n).symm.trans he⟩⟩

/-- The vertical tail threshold is allowed to vary with the point.
Every cofinal set of finite levels suffices. -/
theorem rowTrace_support (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B)
    (ht : OnSupport (fun i => Order.succ (omegaStep (k i))) C τ)
    {T : Set (I × ℕ)} (hT : ∀ j ∈ C, (j,0) ∈ B τ →
      ∀ n : ℕ, ∃ m ≥ n, (j,m+1) ∈ T) : OnSupport (rowArray k) T τ := by
  have hr := rowArray_regular hk
  have hpr := rowArray_progressive hk hp
  let e (i : I) := (i,0)
  have hs : OnSupport (rowArray k) (e '' C) τ :=
    (onSupport_image_local e hr C (fun i _ => (mk_set_le C).trans_lt
      ((hp i).trans ((lt_omegaStep _).trans (Order.lt_succ _))))).mpr ht
  rcases hs.split (B τ) with hs|hs
  · apply (onSupport_closure hr hpr).mp
    apply hs.mono
    rintro _ ⟨⟨j,hj,rfl⟩,hmem⟩
    exact omegaStep_support (hk j) hr (hw j) (r := fun n => (j,n+1)) (fun _ => rfl)
      (hT j hj hmem)
  obtain ⟨U,hu,hn,hc⟩ := hs
  have hlarge := (hu.small_or_compl_small (B τ)).resolve_left
    (ultra_generator hr hpr (hB.generates _) hu hc)
  exact (hn (U.subset_small hlarge fun _ hi => hi.2)).elim

/-- A trace may use several columns on the same finite level. -/
def packetIndex (F : ℕ → Set I) (R : Set ℕ) : Set (I × ℕ) :=
  ⋃ n ∈ R, (fun i => (i,n+1)) '' F n

theorem packetIndex_mono (F : ℕ → Set I) {R S : Set ℕ} (hs : R ⊆ S) :
    packetIndex F R ⊆ packetIndex F S := by
  intro p hp
  obtain ⟨n,hn,hp⟩ := mem_iUnion₂.mp hp
  exact mem_iUnion₂.mpr ⟨n,hs hn,hp⟩

/-- All coordinates selected at a finite height must be labels
of that very row on the prescribed original support C. -/
def FiniteRowPacket (k : I → Cardinal.{u}) (C : Set I) (τ : Cardinal.{u})
    (F : ℕ → Set I) : Prop :=
  (∀ n, (F n).Finite) ∧
  (∀ n, ∀ j ∈ F n, finStep (k j) (n+1) < τ ∧
    OnSupport (fun i => finStep (k i) (n+1)) C (finStep (k j) (n+1))) ∧
  (belowIdeal (rowArray k) (Order.succ τ)).Small (packetIndex F univ) ∧
  ∀ R : Set ℕ, IsCofinal R → OnSupport (rowArray k) (packetIndex F R) τ

/-- A fixed finite list at a single positive level. The label of
each retained generator lies in the *support spectrum* of the row. -/
theorem rowTrace_cover [Nonempty I] (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hB : JechSystem (rowArray k) B) (ht : τ < μ) (n : ℕ)
    (hrow : ∀ ν < μ, OnSupport (fun i => finStep (k i) (n+1)) C ν →
      ν ∈ range (fun i => finStep (k i) (n+1))) :
    ∃ P : Set I, P.Finite ∧
      (∀ j ∈ P, (j,n+1) ∈ B τ ∧
        OnSupport (fun i => finStep (k i) (n+1)) C (finStep (k j) (n+1))) ∧
      ∀ i ∈ C, (i,n+1) ∈ B τ → ∃ j ∈ P, (i,n+1) ∈ B (finStep (k j) (n+1)) := by
  classical
  have hr := rowArray_regular hk
  have hpr := rowArray_progressive hk hp
  let e (i : I) := (i,n+1)
  let S := e '' (C ∩ e ⁻¹' B τ)
  have hs : S ⊆ B τ := by rintro _ ⟨i,hi,rfl⟩; exact hi.2
  obtain ⟨L,hL,hcov⟩ := hB.compact_cover hr hpr S
  have htest (ν : L) : OnSupport (fun i => finStep (k i) (n+1)) C ν.val :=
    (onSupport_image_local e hr C (fun i _ =>
      (mk_set_le C).trans_lt ((hp i).trans (lt_finStep_succ _ n)))).mp
      ((hL _ ν.property).mono (image_mono inter_subset_left))
  have hle (ν : L) := Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp
    (hB.generates τ).small _ ((hL _ ν.property).mono hs))
  choose g hg using fun ν : L => hrow ν.val ((hle ν).trans_lt ht) (htest ν)
  change ∀ ν : L, finStep (k (g ν)) (n+1) = ν.val at hg
  refine ⟨range g,finite_range g,?_,?_⟩
  · rintro _ ⟨ν,rfl⟩
    constructor
    · rw [← hB.closed τ]
      change OnSupport (rowArray k) (B τ) (finStep (k (g ν)) (n+1))
      rw [hg ν]
      exact (hL _ ν.property).mono hs
    rw [hg ν]
    exact htest ν
  intro i hi h
  obtain ⟨ν,hν,hiν⟩ := hcov _ (show e i ∈ S from ⟨i,⟨hi,h⟩,rfl⟩)
  refine ⟨g ⟨ν,hν⟩,mem_range_self _,?_⟩
  rw [hg ⟨ν,hν⟩]
  exact hiν

/-- Keep one *fixed* family of finite packets. It works over every
unbounded set of natural numbers, not just after choosing a thinner
family as a function of that set. -/
theorem finiteRowPacket_of_support [Nonempty I]
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hrow : ∀ n : ℕ, ∀ ν < μ, OnSupport (fun i => finStep (k i) (n+1)) C ν →
      ν ∈ range (fun i => finStep (k i) (n+1)))
    (ht : τ < μ)
    (hs : OnSupport (fun i => Order.succ (omegaStep (k i))) C τ) :
    ∃ F, FiniteRowPacket k C τ F := by
  classical
  have hr := rowArray_regular hk
  have hpr := rowArray_progressive hk hp
  obtain ⟨B,hB⟩ := jech_9_5 hr hpr
  choose P hf hb hc using fun n => rowTrace_cover hk hp hB ht n (hrow n)
  obtain ⟨r,hgt⟩ := bounded_finStep_height τ
  let F (n : ℕ) := {j ∈ P n | r ≤ n}
  refine ⟨F,fun n => (hf n).subset inter_subset_left,?_,?_,?_⟩
  · intro n j hj
    obtain ⟨hm,hp'⟩ := hb n j hj.1
    have hs' : OnSupport (rowArray k) (B τ) (finStep (k j) (n+1)) :=
      subset_pcfClosure hr _ hm
    exact ⟨lt_of_le_of_ne (Order.lt_succ_iff.mp
      ((below_iff_onSupport hr).mp (hB.generates _).small _ hs')) (hgt n hj.2 _),hp'⟩
  · apply (belowIdeal _ _).subset_small (hB.generates τ).small
    intro p hp'
    obtain ⟨n,_,j,hj,rfl⟩ := mem_iUnion₂.mp hp'
    exact (hb n j hj.1).1
  intro R hR
  let S := {p : I × ℕ | ∃ n ∈ R, r ≤ n ∧ p.2 = n+1 ∧ p.1 ∈ C ∧ p ∈ B τ}
  have hn : OnSupport (rowArray k) S τ := by
    apply rowTrace_support hk hp hw hB hs
    intro j hj hmem n
    obtain ⟨m,hm⟩ := omegaStep_tail (hk j) hr hpr (hw j)
      (r := fun z => (j,z+1)) (fun _ => rfl) (hB.generates _)
    obtain ⟨z,hz,hl⟩ := hR (max (max n r) m)
    obtain ⟨hl',hz₃⟩ := max_le_iff.mp hl
    obtain ⟨hz₁,hz₂⟩ := max_le_iff.mp hl'
    exact ⟨z,hz₁,z,hz,hz₂,rfl,hj,hB.transitive _ (j,0) hmem (hm _ hz₃)⟩
  apply hB.compress hr hpr hn
  · intro p hp'
    obtain ⟨n,_,j,hj,rfl⟩ := mem_iUnion₂.mp hp'
    exact (hb n j hj.1).1
  rintro ⟨i,u⟩ ⟨n,hn',hl,hu,hi,hmem⟩
  change u = n+1 at hu
  subst u
  obtain ⟨j,hj,hij⟩ := hc n i hi hmem
  exact ⟨(j,n+1),mem_iUnion₂.mpr ⟨n,hn',j,⟨hj,hl⟩,rfl⟩,hij⟩

end InfinitaryCombinatorics.PCF
