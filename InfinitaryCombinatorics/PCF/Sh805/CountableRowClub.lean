import InfinitaryCombinatorics.PCF.OmegaLimitClub
import InfinitaryCombinatorics.PCF.PrescribedPpCuts
import InfinitaryCombinatorics.PCF.StationaryIdeal

/-!
# Compressing sets of original coordinates by actual generator labels

Two uses of compactness have to be performed with the same family of
generators. The intermediate labels are original factors, which is why
the member form of transitivity suffices even for a large spectrum.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {B : Cardinal.{u} → Set I}
  {S T : Set I} {τ : Cardinal.{u}}

/-- A generator cover by labels from the restricted spectrum. -/
theorem JechSystem.compact_cover [Nonempty I] (h : JechSystem a B)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (S : Set I) :
    ∃ F : Finset Cardinal.{u}, (∀ ν ∈ F, OnSupport a S ν) ∧
      ∀ i ∈ S, ∃ ν ∈ F, i ∈ B ν := by
  classical
  obtain ⟨b,_,hb,_⟩ := progressive_enumeration hr hp
  obtain ⟨F,hF,hc⟩ := finite_cover hr hp (B := B ∘ b) (fun ν => (hb ν).mp)
    (fun x => h.generates _) S
  refine ⟨F.image b,fun ν hv => ?_,fun i hi => ?_⟩
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
    exact hF x hx
  obtain ⟨x,hx,hix⟩ := mem_iUnion₂.mp (hc hi)
  exact ⟨b x,Finset.mem_image_of_mem _ hx,hix⟩

/-- Replacing a support by labels of generators covering it
preserves the top if the replacements lie inside that top generator. -/
theorem JechSystem.compress (h : JechSystem a B)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hs : OnSupport a S τ) (ht : T ⊆ B τ)
    (hc : ∀ i ∈ S, ∃ j ∈ T, i ∈ B (a j)) : OnSupport a T τ := by
  classical
  obtain ⟨i,_,_⟩ := hs.lower hr
  letI : Nonempty I := ⟨i⟩
  obtain ⟨b,_,hb,_⟩ := progressive_enumeration hr hp
  obtain ⟨F,hF,hcov⟩ := finite_cover hr hp (B := B ∘ b) (fun ν => (hb ν).mp)
    (fun x => h.generates _) T
  obtain ⟨U,hu,hn,htcf⟩ := hs
  have ev := (hu.small_or_compl_small (· ∈ S)).resolve_left hn
  obtain ⟨x,hx,he⟩ := hu.exists_eventually_of_finset_cover
    (P := fun x i => i ∈ B (b x)) F (U.eventually_mono ev fun i hi => by
      obtain ⟨j,hj,hij⟩ := hc i hi
      obtain ⟨x,hx,hjx⟩ := mem_iUnion₂.mp (hcov hj)
      exact ⟨x,hx,h.transitive (b x) j hjx hij⟩)
  have hpos : ¬ U.Small (· ∈ (B (b x))) := fun hs =>
    hu.not_small_and_compl_small _ ⟨hs,he⟩
  have hle := Order.lt_succ_iff.mp ((cofBelow_iff a htcf _).mp
    ((h.generates (b x)).small U hu hpos))
  have hge := Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp
    (h.generates τ).small _ ((hF x hx).mono ht))
  rw [le_antisymm hle hge]
  exact hF x hx

end InfinitaryCombinatorics.PCF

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
  | ind τ ih =>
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
  have hlarge := (hu.small_or_compl_small (· ∈ (B τ))).resolve_left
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
  (belowIdeal (rowArray k) (Order.succ τ)).Small (· ∈ (packetIndex F univ)) ∧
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
  refine ⟨F,fun n => (hf n).subset (show F n ⊆ P n from fun _ h => h.1),?_,?_,?_⟩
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

/-!
# One countable cut for all thinnings of a finite-row packet

Minimize the cutoff for *all* unbounded thinnings of one unbounded
set of heights. A single occurrence on one subsequence would not
allow the same cutoff to be retained. We use ≤ at the minimizing
step, then remove the finitely many levels where equality is possible.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ χ : Cardinal.{u}}
  {C : Set I} {F : ℕ → Set I} {R : Set ℕ}

theorem packetIndex_countable (h : ∀ n, (F n).Finite) (R : Set ℕ) :
    (packetIndex F R).Countable :=
  (Set.to_countable R).biUnion (fun n _ => ((h n).image (fun i => (i,n+1))).countable)

/-- All the tests below concern the same family of finite levels,
the same cofinal thinning, the same cut, and the same top label. -/
def PersistentPacket (k : I → Cardinal.{u}) (F : ℕ → Set I) (R : Set ℕ)
    (χ τ : Cardinal.{u}) : Prop :=
  IsCofinal R ∧ 0 < χ ∧ ∀ S ⊆ R, IsCofinal S → ∀ ξ < χ,
    OnSupport (rowArray k) (packetIndex F S ∩ {p | ξ < rowArray k p ∧ rowArray k p < χ}) τ

theorem FiniteRowPacket.persistent (h : FiniteRowPacket k C τ F)
    (hk : ∀ i, ℵ₀ ≤ k i) :
    ∃ R χ, PersistentPacket k F R χ τ := by
  let A := {η : Cardinal.{u} | ∃ T : Set ℕ, IsCofinal T ∧
    ∀ S ⊆ T, IsCofinal S → OnSupport (rowArray k)
      (packetIndex F S ∩ {p | rowArray k p ≤ η}) τ}
  have ht : τ ∈ A := by
    refine ⟨univ,fun n => ⟨n,trivial,le_rfl⟩,fun S _ hs => ?_⟩
    apply (h.2.2.2 S hs).mono
    intro p hp
    refine ⟨hp,?_⟩
    obtain ⟨n,_,j,hj,rfl⟩ := mem_iUnion₂.mp hp
    exact (h.2.1 n j hj).1.le
  obtain ⟨η,hη,hmin⟩ := Cardinal.lt_wf.has_min A ⟨τ,ht⟩
  obtain ⟨T,hT,hall⟩ := hη
  obtain ⟨p,hp,_⟩ := (hall T Subset.rfl hT).lower (rowArray_regular hk)
  have hpos : 0 < η := (aleph0_pos.trans_le (rowArray_regular hk p).aleph0_le).trans_le hp.2
  obtain ⟨m,hm⟩ := bounded_finStep_height η
  let R := T ∩ Ici m
  have hR : IsCofinal R := by
    intro n
    obtain ⟨s,hs,hns⟩ := hT (max n m)
    exact ⟨s,⟨hs,(max_le_iff.mp hns).2⟩,(max_le_iff.mp hns).1⟩
  refine ⟨R,η,hR,hpos,fun S hS hs ξ hξ => ?_⟩
  by_contra hn
  apply hmin ξ _ hξ
  refine ⟨S,hs,fun Q hQ hq => ?_⟩
  have ho := hall Q (hQ.trans (hS.trans inter_subset_left)) hq
  rcases ho.split {p | rowArray k p ≤ ξ} with hu | hu
  · exact hu.mono fun _ hp => ⟨hp.1.1,hp.2⟩
  exfalso
  apply hn
  apply hu.mono
  intro p hp
  refine ⟨packetIndex_mono F hQ hp.1.1,lt_of_not_ge hp.2,lt_of_le_of_ne hp.1.2 ?_⟩
  obtain ⟨n,hn,j,_,rfl⟩ := mem_iUnion₂.mp hp.1.1
  exact hm n (hS (hQ hn)).2 _

theorem PersistentPacket.factorLimit (h : PersistentPacket k F R χ τ)
    (hk : ∀ i, ℵ₀ ≤ k i) :
    FactorLimit (fun p : packetIndex F R => rowArray k p.val) χ := by
  refine ⟨h.2.1,fun ξ hξ => ?_⟩
  obtain ⟨p,hp,_⟩ := (h.2.2 R Subset.rfl h.1 ξ hξ).lower (rowArray_regular hk)
  exact ⟨⟨p,hp.1⟩,hp.2⟩

theorem PersistentPacket.cof (h : PersistentPacket k F R χ τ)
    (hf : ∀ n, (F n).Finite) (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i) :
    χ.IsSingular ∧ χ.ord.cof = ℵ₀ := by
  have hl := h.factorLimit hk
  have hs := hl.singular (fun p => rowArray_regular hk p.val)
    (fun p => (mk_set_le _).trans_lt (rowArray_progressive hk hp p.val))
  exact ⟨hs,le_antisymm (hl.cof_le.trans
    (le_aleph0_iff_set_countable.mpr (packetIndex_countable hf R)))
    (isRegular_cof (isSuccLimit_ord hs.aleph0_le)).aleph0_le⟩

end InfinitaryCombinatorics.PCF

/-!
# One true cofinality over every free choice of packet levels

The finite-row packet may have unbounded finite widths. We do not
replace the ultrafilter on its entries by a selector.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I : Type u} {a k : I → Cardinal.{u}} {τ χ : Cardinal.{u}}
  {C : Set I} {F : ℕ → Set I} {R : Set ℕ}

/-- Compactness of one tcf fibre. The directed family may be large;
the only progressive family of cardinal factors is the original one. -/
theorem directed_trace_tcf {L : Type v} [Nonempty L] (W : L → Set I)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hd : ∀ x y, ∃ z, W z ⊆ W x ∩ W y)
    (hm : ∀ x, OnSupport a (W x) τ)
    (hb : ∀ x, (belowIdeal a (Order.succ τ)).Small (· ∈ (W x))) :
    ∃ U : Ideal I, U.IsUltrafilterDual ∧ (∀ x, U.Eventually (· ∈ (W x))) ∧
      HasTrueCofinality (frame a U) (length τ) := by
  obtain ⟨w⟩ := ‹Nonempty L›
  let K := belowIdeal a τ
  let J : Ideal I := {
    Small := fun P => ∃ x, K.Small (fun i => i ∈ W x ∧ P i)
    empty_small := ⟨w,K.subset_small K.empty_small fun _ h => h.2⟩
    subset_small := by
      rintro _ _ ⟨x,hx⟩ h
      exact ⟨x,K.subset_small hx fun i hi => ⟨hi.1,h i hi.2⟩⟩
    union_small := by
      rintro _ _ ⟨x,hx⟩ ⟨y,hy⟩
      obtain ⟨z,hz⟩ := hd x y
      refine ⟨z,K.subset_small (K.union_small hx hy) fun i hi => ?_⟩
      exact hi.2.imp (fun h => ⟨(hz hi.1).1,h⟩) (fun h => ⟨(hz hi.1).2,h⟩) }
  have hj : J.IsProper := by
    rintro ⟨x,hx⟩
    exact (lt_irrefl τ) ((below_iff_onSupport hr).mp
      (K.subset_small hx (fun _ h => ⟨h,trivial⟩)) _ (hm x))
  obtain ⟨U,hu,hle⟩ := exists_ultrafilterDual_ideal_extending _ hj
  have he (x) : U.Eventually (· ∈ (W x)) :=
    hle _ ⟨x,K.subset_small K.empty_small (fun _ h => h.2 h.1)⟩
  obtain ⟨ν,hν,hc⟩ := ultra_tcf_indexed hr hu
  have hupper := Order.lt_succ_iff.mp ((cofBelow_iff a hc _).mp
    (hb w U hu fun h => hu.not_small_and_compl_small _ ⟨h,he w⟩))
  have hlower : τ ≤ ν := by
    by_contra! h
    obtain ⟨B,hB⟩ := progressive_generator hr hp (show Possible a ν from ⟨hν,U,hu,hc⟩)
    apply ultra_generator hr hp hB hu hc
    exact hle _ ⟨w,K.subset_small (below_mono a (Order.succ_le_iff.mpr h) _ hB.small)
      (fun _ h => h.2)⟩
  exact ⟨U,hu,he,(le_antisymm hupper hlower) ▸ hc⟩

/-- Any prescribed filter base on the cofinal subsequence lifts to
a single ultrafilter over the entries, preserving both the limit
of the factors and the given true cofinality. -/
theorem PersistentPacket.lift (h : PersistentPacket k F R χ τ)
    (hf : FiniteRowPacket k C τ F)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    {P : Set (Set ℕ)} (hne : P.Nonempty)
    (hc : ∀ S ∈ P, S ⊆ R ∧ IsCofinal S)
    (hd : ∀ S ∈ P, ∀ T ∈ P, ∃ V ∈ P, V ⊆ S ∩ T) :
    ∃ U : Ideal (I × ℕ), U.IsUltrafilterDual ∧
      (∀ S ∈ P, U.Eventually (· ∈ (packetIndex F S))) ∧
      U.Eventually (fun p => rowArray k p < χ) ∧
      (∀ ξ < χ, U.Eventually (fun p => ξ < rowArray k p)) ∧
      HasTrueCofinality (frame (rowArray k) U) (length τ) := by
  obtain ⟨S,hS⟩ := hne
  let x : P := ⟨S,hS⟩
  let y : Iio χ := ⟨0,h.2.1⟩
  letI : Nonempty (P × Iio χ) := ⟨(x,y)⟩
  let W (p : P × Iio χ) := packetIndex F p.1.val ∩
    {q | p.2.val < rowArray k q ∧ rowArray k q < χ}
  have hdir : ∀ p q, ∃ z, W z ⊆ W p ∩ W q := by
    rintro ⟨p,i⟩ ⟨q,j⟩
    obtain ⟨V,hV,hs⟩ := hd _ p.property _ q.property
    refine ⟨(⟨V,hV⟩,⟨max i.val j.val,max_lt (show i.val < χ from i.property) (show j.val < χ from j.property)⟩),?_⟩
    intro z hz
    obtain ⟨hi,hj⟩ := max_lt_iff.mp hz.2.1
    exact ⟨⟨packetIndex_mono _ (hs.trans inter_subset_left) hz.1,hi,hz.2.2⟩,
      packetIndex_mono _ (hs.trans inter_subset_right) hz.1,hj,hz.2.2⟩
  obtain ⟨U,hu,he,ht⟩ := directed_trace_tcf W (rowArray_regular hk)
    (rowArray_progressive hk hp) hdir
    (fun p => h.2.2 _ (hc _ p.1.property).1 (hc _ p.1.property).2 _ p.2.property)
    (fun p => (belowIdeal _ _).subset_small hf.2.2.1
      (fun _ hz => packetIndex_mono F (subset_univ _) hz.1))
  exact ⟨U,hu,fun T hT => U.eventually_mono (he (⟨T,hT⟩,y)) fun _ h => h.1,
    U.eventually_mono (he (x,y)) fun _ h => h.2.2,
    fun ξ hξ => U.eventually_mono (he (x,⟨ξ,hξ⟩)) fun _ h => h.2.1,ht⟩

/-- Consequently the bad label is genuinely represented at this
one cut at ordinary countable width, without assuming that arbitrary
initial segments of the prescribed sequence have countable size. -/
theorem PersistentPacket.representable (h : PersistentPacket k F R χ τ)
    (hf : FiniteRowPacket k C τ F) (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i) :
    GammaRepresentable χ (Order.succ χ.ord.cof) ℵ₀ τ := by
  obtain ⟨hm,hcf⟩ := h.cof hf.1 hk hp
  obtain ⟨U,hu,he,hb,hl,ht⟩ := h.lift hf hk hp (P := {R}) ⟨R,rfl⟩
    (by rintro S rfl; exact ⟨Subset.rfl,h.1⟩)
    (by rintro S rfl T rfl; exact ⟨_,rfl,fun _ hs => ⟨hs,hs⟩⟩)
  have hr := rowArray_regular hk
  obtain ⟨ν,hν,hc⟩ := ultra_tcf_indexed hr hu
  have hv : τ.IsRegular := (unique_tcf _ hc ht) ▸ hν
  let T := packetIndex F R ∩ {p | rowArray k p < χ}
  have hT : U.Eventually (· ∈ T) := U.eventually_and (he R rfl) hb
  have he' : #T ≤ χ.ord.cof := (mk_le_mk_of_subset inter_subset_left).trans
    ((le_aleph0_iff_set_countable.mpr (packetIndex_countable hf.1 R)).trans_eq hcf.symm)
  obtain ⟨hj,ht'⟩ := restrict_tcf hr hu.isProper hv ht hT
  refine GammaRepresentable.of_product (a := fun p : T => rowArray k p.val) hm
    (Order.succ_le_iff.mpr hm.cof_ord_lt) (Order.lt_succ_iff.mpr he')
    (fun p => hr p.val) (fun p => p.property.2) hj (complete_aleph0 _) ?_ hv ht'
  intro ξ hξ
  apply U.subset_small (hl ξ hξ)
  rintro _ ⟨p,rfl,hn⟩
  exact hn

/-- Fix *any* free ultrafilter on the levels containing the chosen
thinning. It is exactly the projection of an ultrafilter witnessing
the same tcf and the same limit cut on the packet. -/
theorem PersistentPacket.lift_ultra (h : PersistentPacket k F R χ τ)
    (hf : FiniteRowPacket k C τ F) (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    {D : Ideal ℕ} (hd : D.IsUltrafilterDual) (he : D.Eventually (· ∈ R))
    (htail : ∀ m, D.Eventually fun n => m ≤ n) :
    ∃ U : Ideal (I × ℕ), U.IsUltrafilterDual ∧
      (∀ S : Set ℕ, U.Eventually (· ∈ (packetIndex F S)) ↔ D.Eventually (· ∈ S)) ∧
      U.Eventually (fun p => rowArray k p < χ) ∧
      (∀ ξ < χ, U.Eventually (fun p => ξ < rowArray k p)) ∧
      HasTrueCofinality (frame (rowArray k) U) (length τ) := by
  let P := {S : Set ℕ | S ⊆ R ∧ D.Eventually (· ∈ S)}
  have hc : ∀ S ∈ P, S ⊆ R ∧ IsCofinal S := by
    refine fun S hs => ⟨hs.1,fun m => ?_⟩
    by_contra hn
    exact hd.isProper.not_eventually_of_forall_not (fun n h => hn ⟨n,h⟩)
      (D.eventually_and hs.2 (htail m))
  obtain ⟨U,hu,hS,hb,hl,ht⟩ := h.lift hf hk hp (P := P) ⟨R,Subset.rfl,he⟩ hc
    (fun S hs T ht => ⟨S ∩ T,⟨inter_subset_left.trans hs.1,D.eventually_and hs.2 ht.2⟩,Subset.rfl⟩)
  have up (S : Set ℕ) (hs : D.Eventually (· ∈ S)) : U.Eventually (· ∈ (packetIndex F S)) :=
    U.eventually_mono (hS (S ∩ R) ⟨inter_subset_right,D.eventually_and hs he⟩)
      fun _ hx => packetIndex_mono F inter_subset_left hx
  refine ⟨U,hu,fun S => ⟨?_,up S⟩,hb,hl,ht⟩
  intro hlarge
  by_contra hn
  have hsmall := (hd.small_or_compl_small (· ∈ S)).resolve_right hn
  have hcompl : D.Eventually (· ∈ (Sᶜ : Set ℕ)) :=
    D.subset_small hsmall fun _ hn' => Classical.byContradiction hn'
  apply hu.isProper.not_eventually_of_forall_not _ (U.eventually_and hlarge (up _ hcompl))
  rintro p ⟨hp₁,hp₂⟩
  obtain ⟨n,hn,i,_,rfl⟩ := mem_iUnion₂.mp hp₁
  obtain ⟨m,hm,j,_,hmn⟩ := mem_iUnion₂.mp hp₂
  have hmn' : m = n := Nat.succ.inj (congrArg Prod.snd hmn)
  exact hm (hmn'.symm ▸ hn)

end InfinitaryCombinatorics.PCF

/-!
# Countable-width packets at a limit of the original base sequence

A necessary condition on a counterexample to the global ω+1 club
in Sh:805, Theorem 2.7. No prescribed tcf at a finite row is assumed.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ χ μ : Cardinal.{u}}
  {C : Set I} {F : ℕ → Set I} {R : Set ℕ}

/-- A packet at a missing ω+1 label cannot stop inside any ω block.
Even after deleting levels in an arbitrary way, provided cofinally
many remain, its base cardinals below the cut are cofinal. -/
theorem PersistentPacket.base_hits (h : PersistentPacket k F R χ τ)
    (hf : FiniteRowPacket k C τ F) (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : τ ∉ range (fun i => Order.succ (omegaStep (k i))))
    {S : Set ℕ} (hS : S ⊆ R) (hs : IsCofinal S) :
    ∀ ξ < χ, ∃ n ∈ S, ∃ i ∈ F n, ξ < k i ∧ omegaStep (k i) < χ := by
  have ht := h.representable hf hk hp
  have hm := ht.1
  have hne (i) : χ ≠ omegaStep (k i) := by
    intro heq
    have hb := ht.le_pp.trans_eq (ppGammaStrict_cof hm)
    rw [heq,hw i] at hb
    exact hbad ⟨i,le_antisymm (Order.succ_le_iff.mpr (heq.symm.trans_lt ht.2.1)) hb⟩
  have hit (ξ) (hξ : ξ < χ) :
      ∃ n ∈ S, ∃ i ∈ F n, ξ < finStep (k i) (n+1) ∧ omegaStep (k i) < χ := by
    obtain ⟨p,⟨hp',ha,hb⟩,_⟩ := (h.2.2 S hS hs ξ hξ).lower (rowArray_regular hk)
    obtain ⟨n,hn,i,hi,rfl⟩ := mem_iUnion₂.mp hp'
    exact ⟨n,hn,i,hi,ha,lt_of_le_of_ne
      (omegaStep_le ((lt_finStep_succ (k i) n).trans hb) hm) (hne i).symm⟩
  intro ξ hξ
  obtain ⟨n,_,i,_,hi,hi'⟩ := hit ξ hξ
  obtain ⟨m,hm',j,hj,hj',hj''⟩ := hit _ hi'
  refine ⟨m,hm',j,hj,?_,hj''⟩
  exact (hi.trans (finStep_lt_omegaStep _ _)).trans_le (le_of_not_gt fun hn =>
    (finStep_lt hn (omegaStep_singular (hk i)) (m+1)).not_ge hj'.le)

/-- The point is an actual limit of the original sequence, not a
postulated regular cardinal or an arbitrarily chosen small support.
Along the one selected set of levels the conclusion holds eventually
for each fixed lower bound. -/
theorem PersistentPacket.location [LinearOrder I] [WellFoundedLT I]
    (h : PersistentPacket k F R χ τ) (hf : FiniteRowPacket k C τ F)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (ht : τ < μ) (hbad : τ ∉ range (fun i => Order.succ (omegaStep (k i)))) :
    ∃ t, Order.IsSuccLimit t ∧ k t = χ ∧
      ∀ ξ < χ, ∃ m : ℕ, ∀ n ∈ R, m ≤ n → ∃ j ∈ F n, ξ < k j ∧ j < t := by
  have hχ := (h.representable hf hk hp).2.1
  obtain ⟨x,hx⟩ := he _ (hχ.trans ht)
  obtain ⟨t,ht',hmin⟩ := wellFounded_lt.has_min {j | χ ≤ k j} ⟨x,hx.le⟩
  change χ ≤ k t at ht'
  have hl (j) (hj : j < t) : k j < χ := lt_of_not_ge (fun he => hmin j he hj)
  have he' (ξ) (hξ : ξ < χ) : ∃ j < t, ξ < k j := by
    obtain ⟨n,_,j,_,hj,hb⟩ := h.base_hits hf hk hp hw hbad Subset.rfl h.1 ξ hξ
    exact ⟨j,hg.lt_iff_lt.mp (((lt_omegaStep _).trans hb).trans_le ht'),hj⟩
  have htlim : Order.IsSuccLimit t := by
    apply isSuccLimit_of_mem_strictLimitPoints_univ
    obtain ⟨j,hj,_⟩ := he' 0 h.2.1
    refine ⟨⟨j,hj⟩,fun z hz => ?_⟩
    obtain ⟨i,hi,hzi⟩ := he' _ (hl z hz)
    exact ⟨i,trivial,hg.lt_iff_lt.mp hzi,hi⟩
  have hkt : k t = χ := by
    apply le_antisymm _ ht'
    by_contra! hn
    obtain ⟨j,hj,hj'⟩ := hc _ htlim χ hn
    exact (hl j hj).not_ge hj'.le
  refine ⟨t,htlim,hkt,fun ξ hξ => ?_⟩
  let S := {n ∈ R | ¬∃ j ∈ F n, ξ < k j ∧ j < t}
  by_contra hn
  have hco : IsCofinal S := by
    intro m
    by_contra hno
    exact hn ⟨m,fun n hn' hmn => Classical.byContradiction fun hb => hno ⟨n,⟨hn',hb⟩,hmn⟩⟩
  obtain ⟨n,hn,j,hj,hξj,hb⟩ := h.base_hits hf hk hp hw hbad
    (show S ⊆ R from fun _ h => h.1) hco ξ hξ
  exact hn.2 ⟨j,hj,hξj,hg.lt_iff_lt.mp (((lt_omegaStep _).trans hb).trans_le ht')⟩

variable {δ : Cardinal.{u}} {b : Point δ → Cardinal.{u}}

/-- From a global failure on the ω+1 row, obtain an actual missing
label on a subclub of any prescribed club and a countable collection
of finite rows representing it robustly at a fixed countable cut. -/
theorem FiniteRowClub.countable_packet_of_failure (hf : FiniteRowClub b μ)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ i, δ < b i)
    (hg : StrictMono b) (hc : ContinuousBelow b)
    (he : ∀ ξ < μ, ∃ i, ξ < b i)
    (hw : ∀ i, pseudopower (omegaStep (b i)) = Order.succ (omegaStep (b i)))
    (hbad : ¬ OmegaOneClub b μ) {D : Set (Point δ)} (hD : IsClub D) :
    ∃ E ⊆ D, IsClub E ∧ ∃ τ < μ,
      OnSupport (fun j => Order.succ (omegaStep (b j))) E τ ∧
      τ ∉ range (fun j => Order.succ (omegaStep (b j))) ∧
      ∃ F R t, FiniteRowPacket b E τ F ∧ PersistentPacket b F R (b t) τ ∧
        Order.IsSuccLimit t ∧ Order.cof (Iio t) = ℵ₀ ∧ (b t).IsSingular ∧
        b t < τ ∧ τ ≤ pseudopower (b t) ∧
        ∀ ξ < b t, ∃ m : ℕ, ∀ n ∈ R, m ≤ n → ∃ j ∈ F n, ξ < b j ∧ j < t := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  choose C hC hrow using hf
  let E := D ∩ ⋂ n, C n
  have hE : IsClub E := hD.inter hcf (IsClub.iInter hcf hω hC)
  have hn : ¬ ∀ τ < μ, OnSupport (fun j => Order.succ (omegaStep (b j))) E τ →
      τ ∈ range (fun j => Order.succ (omegaStep (b j))) := fun h => hbad ⟨E,hE,h⟩
  push Not at hn
  obtain ⟨τ,ht,hs,hb⟩ := hn
  have h0 (i) := (hu.trans (hk i)).le
  have hp' (i) := (mk_ord_toType δ).trans_lt (hk i)
  obtain ⟨F,hF⟩ := finiteRowPacket_of_support (C := E) h0 hp' hw
    (fun n ν hν ho => hrow n ν hν (ho.mono fun j (hi : j ∈ E) => mem_iInter.mp hi.2 n)) ht hs
  obtain ⟨R,χ,hR⟩ := hF.persistent h0
  obtain ⟨t,ht',rfl,hfinal⟩ := hR.location hF h0 hp' hg hc he hw ht hb
  have hrep := hR.representable hF h0 hp'
  exact ⟨E,inter_subset_left,hE,τ,ht,hs,hb,F,R,t,hF,hR,ht',
    (hc.cof_eq_at hg ht').symm.trans (hR.cof hF.1 h0 hp').2,hrep.1,hrep.2.1,
    hrep.le_pp.trans_eq (ppGammaStrict_cof hrep.1),hfinal⟩

end InfinitaryCombinatorics.PCF
