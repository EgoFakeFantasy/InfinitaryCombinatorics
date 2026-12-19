import InfinitaryCombinatorics.PCF.Sh805.PacketReadouts

/-!
# The terminal readout at the replacement site

When a packet and the terminal column of its replacement have
different labels, the discrepancy is witnessed by one generator.
It is bounded in height on each entire ω-block, even if the base
sequence contains many different cardinals in this block.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {k : I → Cardinal.{u}} {B : Cardinal.{u} → Set (I × ℕ)}
  {τ ν : Cardinal.{u}} {U : Ideal X}

/-- The comparison is uniform in the base point within an ω-block. -/
theorem JechSystem.block_agreement (hB : JechSystem (rowArray k) B)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (η : Cardinal.{u}) (x : I) :
    ∃ m : ℕ, ∀ t, omegaStep (k t) = omegaStep (k x) → ∀ n ≥ m,
      ((t,n+1) ∈ B η ↔ (t,0) ∈ B η) := by
  classical
  have hr := rowArray_regular hk
  have hg := rowArray_progressive hk hp
  have hs := omegaStep_singular (hk x)
  let M := omegaStep (k x)
  have hb : ∃ ξ < M, ∀ z, ξ < rowArray k z → rowArray k z < M →
      (z ∈ B η ↔ (x,0) ∈ B η) := by
    by_cases hx : (x,0) ∈ B η
    · obtain ⟨ξ,hξ,h⟩ := (hB.generates (Order.succ M)).tail_of_minimal_pp
        hs hr hg (hw x)
      exact ⟨ξ,hξ,fun z hz hz' =>
        ⟨fun _ => hx,fun _ => hB.transitive _ (x,0) hx (h z hz hz')⟩⟩
    by_contra! hh
    have hco (ξ) (hξ : ξ < M) : ∃ z ∈ B η, ξ < rowArray k z ∧ rowArray k z < M := by
      obtain ⟨z,hz,hz',hne⟩ := hh ξ hξ
      exact ⟨z,by simpa [hx] using hne,hz,hz'⟩
    obtain ⟨ρ,hρ,hρ',ho⟩ := cofinal_support_pp hs hr hco
    have eq : ρ = Order.succ M := le_antisymm (hρ'.trans_eq (hw x)) hρ
    apply hx
    rw [← hB.closed η]
    change OnSupport (rowArray k) (B η) (Order.succ M)
    exact eq ▸ ho
  obtain ⟨ξ,hξ,h⟩ := hb
  let S := {κ | ∃ i, k i = κ ∧ omegaStep κ = M}
  obtain ⟨_,⟨y,rfl,hy⟩,hmin⟩ := wellFounded_lt.has_min S ⟨k x,x,rfl,rfl⟩
  obtain ⟨m,hm⟩ := below_omegaStep (hξ.trans_eq hy.symm)
  refine ⟨m,fun t ht n hn => ?_⟩
  have hle : k y ≤ k t := le_of_not_gt (hmin _ ⟨t,rfl,ht⟩)
  have hlow := (hm.trans_le ((finStep_strictMono _).monotone (Nat.succ_le_succ hn))).trans_le
    ((finStep_strictMono_base _).monotone hle)
  refine (h (t,n+1) hlow ((finStep_lt_omegaStep _ _).trans_eq ht)).trans ?_
  rw [hB.mem_iff hr hg η (x,0),hB.mem_iff hr hg η (t,0)]
  change B (Order.succ M) ⊆ B η ↔ B (Order.succ (omegaStep (k t))) ⊆ B η
  rw [ht]

/-- A mismatch of true cofinalities at one ultrafilter is confined
to the exceptional finite-height part of each block. -/
theorem JechSystem.block_mismatch (hB : JechSystem (rowArray k) B)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hu : U.IsUltrafilterDual) (hc : ∀ z, #X < rowArray k z)
    (t : X → I) (n : X → ℕ)
    (ht : HasTrueCofinality (frame (fun x => finStep (k (t x)) (n x + 1)) U) (length τ))
    (hv : HasTrueCofinality (frame (fun x => Order.succ (omegaStep (k (t x)))) U) (length ν))
    (hne : ν ≠ τ) :
    ∃ S : Set X, U.Eventually (· ∈ S) ∧
      (∀ x ∈ S, ¬ ((t x,n x + 1) ∈ B (min ν τ) ↔ (t x,0) ∈ B (min ν τ))) ∧
      ∀ i, ∃ m : ℕ, ∀ x ∈ S, omegaStep (k (t x)) = omegaStep (k i) → n x < m := by
  classical
  let r (x : X) := (t x,n x + 1)
  let q (x : X) : I × ℕ := (t x,0)
  have hr := rowArray_regular hk
  have hg := rowArray_progressive hk hp
  have h₁ : HasTrueCofinality (frame (rowArray k ∘ r) U) (length τ) := ht
  have h₂ : HasTrueCofinality (frame (rowArray k ∘ q) U) (length ν) := hv
  have h₃ := (readout_tcf_iff r hr hc hu _).mpr h₁
  have h₄ := (readout_tcf_iff q hr hc hu _).mpr h₂
  let S := {x | ¬ (r x ∈ B (min ν τ) ↔ q x ∈ B (min ν τ))}
  have hS : U.Eventually (· ∈ S) := by
    rcases hne.lt_or_gt with hl|hl
    · have he : U.Eventually fun x => q x ∈ B ν :=
        ((hu.pushforward q).small_or_compl_small _).resolve_left
          (ultra_generator hr hg (hB.generates _) (hu.pushforward _) h₄)
      have hs : (U.pushforward r).Small (· ∈ (B ν)) :=
        ((hu.pushforward _).small_iff_not_eventually _).mpr fun h =>
          hl.not_ge (hB.tcf_le_of_mem (hu.pushforward _) h₃ h)
      have ho : U.Eventually fun x => r x ∉ B ν :=
        U.subset_small hs (fun _ h => not_not.mp h)
      apply U.eventually_mono (U.eventually_and he ho)
      intro x hx
      simp only [S,min_eq_left hl.le]
      exact fun h => hx.2 (h.mpr hx.1)
    have he : U.Eventually fun x => r x ∈ B τ :=
      ((hu.pushforward r).small_or_compl_small _).resolve_left
        (ultra_generator hr hg (hB.generates _) (hu.pushforward _) h₃)
    have hs : (U.pushforward q).Small (· ∈ (B τ)) :=
      ((hu.pushforward _).small_iff_not_eventually _).mpr fun h =>
        hl.not_ge (hB.tcf_le_of_mem (hu.pushforward _) h₄ h)
    have ho : U.Eventually fun x => q x ∉ B τ :=
      U.subset_small hs (fun _ h => not_not.mp h)
    apply U.eventually_mono (U.eventually_and he ho)
    intro x hx
    simp only [S,min_eq_right hl.le]
    exact fun h => hx.2 (h.mp hx.1)
  refine ⟨S,hS,fun _ h => h,fun i => ?_⟩
  obtain ⟨m,hm⟩ := hB.block_agreement hk hp hw (min ν τ) i
  exact ⟨m,fun x hx hix => lt_of_not_ge fun h => hx (hm _ hix _ h)⟩

end InfinitaryCombinatorics.PCF

/-!
# The same replacement-terminal label on the joint law and the graph
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {B : Cardinal.{u} → Set (I × ℕ)}
  {p : I → ℕ → I} {F : ℕ → Set I} {T : Set I}
  {U : Ideal I} {D : Ideal ℕ} {W : Ideal (I × ℕ)} {χ τ : Cardinal.{u}}

/-- Choose the terminal readout and, in the mismatch case, a
generator witnessing the same finite-block obstruction, *before*
the extra readouts and tests are given. -/
def GateRealization (k : I → Cardinal.{u}) (B : Cardinal.{u} → Set (I × ℕ))
    (F : ℕ → Set I) (p : I → ℕ → I) (T : Set I) (τ : Cardinal.{u})
    (W : Ideal (I × ℕ)) : Prop :=
  ∃ (ν : Cardinal.{u}) (S : Set (I × ℕ)), W.Eventually (· ∈ S) ∧
    HasTrueCofinality
      (frame (fun z => Order.succ (omegaStep (k (p z.1 z.2)))) W) (length ν) ∧
    (ν ≠ τ →
      (∀ z ∈ S, ¬ (packetCoord p z.1 z.2 ∈ B (min ν τ) ↔ (p z.1 z.2,0) ∈ B (min ν τ))) ∧
      ∀ i, ∃ m : ℕ, ∀ z ∈ S, omegaStep (k (p z.1 z.2)) = omegaStep (k i) → z.2 < m) ∧
    ∀ (J : Type u), #J ≤ #T →
      ∀ (Z : J → Set (I × ℕ)), (∀ j, W.Eventually (· ∈ (Z j))) →
      ∀ d : J → I × ℕ → I × ℕ,
      ∃ (g : I → ℕ) (V : Ideal I), PacketReadouts k F p τ W d Z V g ∧
        V.Eventually (fun i => i ∈ T ∧ (i,g i) ∈ S) ∧
        (∀ Y : Set I, V.Eventually (· ∈ Y) → #T ≤ #Y) ∧
        HasTrueCofinality
          (frame (fun i => Order.succ (omegaStep (k (p i (g i))))) V) (length ν)

theorem CoupledPacket.gate (h : CoupledPacket k F p U D χ τ W)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i) (hB : JechSystem (rowArray k) B)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hT : ℵ₀ ≤ #T) (he : U.Eventually (· ∈ T)) (hm : ∀ S : Set I, U.Eventually (· ∈ S) → #T ≤ #S) :
    GateRealization k B F p T τ W := by
  classical
  let q (z : I × ℕ) : I × ℕ := (p z.1 z.2,0)
  have hr := rowArray_regular hk
  obtain ⟨ν,_,hν⟩ := ultra_tcf_indexed (fun z => hr (q z)) h.ultra
  have hs : ∃ S : Set (I × ℕ), W.Eventually (· ∈ S) ∧ (ν ≠ τ →
      (∀ z ∈ S, ¬ (packetCoord p z.1 z.2 ∈ B (min ν τ) ↔ (p z.1 z.2,0) ∈ B (min ν τ))) ∧
      ∀ i, ∃ m : ℕ, ∀ z ∈ S, omegaStep (k (p z.1 z.2)) = omegaStep (k i) → z.2 < m) := by
    by_cases hne : ν = τ
    · exact ⟨univ,W.eventually_of_forall fun _ => trivial,fun hh => (hh hne).elim⟩
    obtain ⟨S,hS,hs'⟩ := hB.block_mismatch hk hp hw h.ultra (rowArray_progressive hk hp)
      (fun z => p z.1 z.2) Prod.snd h.target hν hne
    exact ⟨S,hS,fun _ => hs'⟩
  obtain ⟨S,hS,hs'⟩ := hs
  refine ⟨ν,S,hS,hν,hs',?_⟩
  intro J hj Z hz d
  let z' : Option J → Set (I × ℕ) := fun j => j.elim S Z
  let d' : Option J → I × ℕ → I × ℕ := fun j => j.elim q d
  have hz' : ∀ j, W.Eventually (· ∈ (z' j))
    | none => hS
    | some j => hz j
  have hj' : #(Option J) ≤ #T :=
    mk_option.trans_le ((add_le_add hj le_rfl).trans_eq (add_one_eq hT))
  obtain ⟨g,V,hg,hv,hsize⟩ := h.readouts hk hp hB hu ht hT he hm hS hj' hz' d'
  exact ⟨g,V,⟨hg.packet,fun j => hg.keep (some j),fun j => hg.readout (some j)⟩,
    hv,hsize,(hg.readout none ν).mp hν⟩

end InfinitaryCombinatorics.PCF

/-!
# Gitik–Schindler–Shelah 2.7: joint graph obstruction

We work only under the negation of the desired conclusion. This is
not a proof of 2.7. No tcf is assigned to an arbitrary earlier cut.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {δ μ : Cardinal.{u}} {b : Point δ → Cardinal.{u}}

/-- The order of choices is club, bad label, finite sets and map;
then arbitrary actual horizontal witness; then cut; then arbitrary
height ultrafilter through the chosen heights; finally arbitrary
readouts down to the size of a minimum site support. -/
theorem FiniteRowClub.gate_of_failure (hf : FiniteRowClub b μ)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ i, δ < b i)
    (hg : StrictMono b) (hc : ContinuousBelow b)
    (he : ∀ ξ < μ, ∃ i, ξ < b i)
    (hw : ∀ i, pseudopower (omegaStep (b i)) = Order.succ (omegaStep (b i)))
    (hbad : ¬ OmegaOneClub b μ) {A : Set (Point δ)} (hA : IsClub A) :
    ∃ E ⊆ A, IsClub E ∧ ∃ τ < μ,
      OnSupport (fun j => Order.succ (omegaStep (b j))) E τ ∧
      τ ∉ range (fun j => Order.succ (omegaStep (b j))) ∧
      ∃ B F p, JechSystem (rowArray b) B ∧ FinitePacketMap b E τ B F p ∧
        ∀ U : Ideal (Point δ), U.IsUltrafilterDual → U.Eventually (· ∈ E) →
          HasTrueCofinality (frame (fun j => Order.succ (omegaStep (b j))) U) (length τ) →
          ∃ T ⊆ E, ℵ₀ ≤ #T ∧ U.Eventually (· ∈ T) ∧
            (∀ S : Set (Point δ), U.Eventually (· ∈ S) → #T ≤ #S) ∧
            ∃ R t, UniformPacketCut b p U R (b t) ∧
              Order.IsSuccLimit t ∧ Order.cof (Iio t) = ℵ₀ ∧ (b t).IsSingular ∧
              b t < τ ∧ τ ≤ pseudopower (b t) ∧ U.Eventually (· ∈ (Iio t)) ∧
              ∀ D : Ideal ℕ, D.IsUltrafilterDual → D.Eventually (· ∈ R) →
                (∀ m, D.Eventually fun n => m ≤ n) →
                ∃ W, CoupledPacket b F p U D (b t) τ W ∧
                  W.Eventually (fun z => z.1 ≤ p z.1 z.2 ∧ p z.1 z.2 < t) ∧
                  (∀ j < t, W.Eventually fun z => j < p z.1 z.2) ∧
                  GateRealization b B F p T τ W := by
  obtain ⟨E,hE,he',τ,ht,hactual,hmiss,B,F,p,hB,hm,h⟩ :=
    hf.coupling_of_failure hd hu hk hg hc he hw hbad hA
  refine ⟨E,hE,he',τ,ht,hactual,hmiss,B,F,p,hB,hm,fun U hU hC hτ => ?_⟩
  have h0 (i) := (hu.trans (hk i)).le
  have hp (i) := (mk_ord_toType δ).trans_lt (hk i)
  have hr (i) : (Order.succ (omegaStep (b i))).IsRegular :=
    isRegular_succ ((h0 i).trans (lt_omegaStep _).le)
  obtain ⟨T,hT,hlarge,hκ,hmin⟩ := least_infinite_support hr hU hC hτ hmiss
  obtain ⟨R,t,hcut,hlim,hcf,hs,hlt,hpp,hl,hd',_⟩ := h U hU hC hτ
  refine ⟨T,hT,hκ,hlarge,hmin,R,t,hcut,hlim,hcf,hs,hlt,hpp,hl,fun D hD hR htail => ?_⟩
  obtain ⟨W,hj,hord,hgt⟩ := hd' D hD hR htail
  exact ⟨W,hj,hord,hgt,hj.gate h0 hp hB hw hU hτ hκ hlarge hmin⟩

end InfinitaryCombinatorics.PCF
